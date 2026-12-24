# Highlights

This guide states the conjectures, describes how the geometry behind the proofs was found,
and explains that geometry and each proof. For each result it names the Lean declaration and
records what the proof assumes. Links to Lean files are relative, so they point to the
revision being read.
[`scripts/Highlights.lean`](scripts/Highlights.lean) reports the axioms, transitive `sorry`
dependencies, and selected explicit hypotheses for the main declarations. CI compares that
output with [`scripts/highlights.expected`](scripts/highlights.expected). The explanations on
this page are maintained by hand. [`scripts/sorry_report.py`](scripts/sorry_report.py) lists
the declarations that themselves contain `sorry`.

**Reading the status**

* **Proved**: the declaration has no `sorry` dependencies and uses only standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
* **Proved, up to cited results**: the proof depends on cited results left as `sorry`, including
  results whose form in this library is ours.
* **Conditional**: the theorem takes a named proposition as an explicit hypothesis. Any additional
  `sorry` dependencies are listed separately.
* **Stated**: a proposition with no proof in this library. Defining it does not add an axiom.

**Reading the figures**

The Young diagrams use French notation, with the longest row at the bottom. The figures
draw Stanley diagrams ([defined below](#the-conjectures)), in which blue U and green L mark
upper and lower hooks. When two diagrams appear above a line and one below, the two above
are the inputs and the one below is the output. The hook choices shown on the output are
those recorded in the diagram. They name the hooks in the denominator of the coefficient
$g^\lambda_{\mu\nu}$, and the integral pairing uses the opposite hook at each output box.
See [`StanleyDiagram.value`](StanleyConj/StanleyDiagram.lean#L81).

**Contents**

* [The conjectures](#the-conjectures)
* [How the geometry was found](#how-the-geometry-was-found)
* [The geometry: the union correspondence](#the-geometry-the-union-correspondence)
* [Stanley's conjectures](#stanleys-conjectures)
* [The flow polytope of a triple](#the-flow-polytope-of-a-triple)
* [Other results proved along the way](#other-results-proved-along-the-way)
* [Macdonald Laurent and pivot congruences](#macdonald-laurent-and-pivot-congruences)
* [Mickler's 26-term Petersen sum](#micklers-26-term-petersen-sum)
* [Jack pairings with rectangular output](#jack-pairings-with-rectangular-output)
* [Union with a rectangle](#union-with-a-rectangle)
* [Polynomiality for all triples](#polynomiality-for-all-triples)
* [Shifted Jack products](#shifted-jack-products)
* [Jack and Macdonald polynomials](#jack-and-macdonald-polynomials)
* [Matveev–Wei, and the weight of a Stanley diagram](#matveevwei-and-the-weight-of-a-stanley-diagram)
* [Geometric symmetries](#geometric-symmetries)
* [The hook flow polytope](#the-hook-flow-polytope)
* [Jack to Macdonald](#jack-to-macdonald)
* [Stanley sums of chambers](#stanley-sums-of-chambers)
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

Conjecture 8.5 led Mickler to define Stanley diagrams and to restate Stanley's conjectures
in terms of them (*The Stanley Conjecture Revisited*,
[arXiv:2401.01582v3, §1.2–1.3](https://arxiv.org/pdf/2401.01582v3#page=2); *Revisited* below).
A **Stanley diagram** $D$ for $T$ makes a hook choice, U (upper) or L (lower), at each box of
$\mu$, $\nu$ and $\lambda$ (Definition 1.4). *Revisited* works with the coefficient
$g^\lambda_{\mu\nu}=g_{\mu\nu;\lambda}/j_\lambda$ and puts the hooks of $\lambda$ in the
denominator. Since $j_\lambda$ is the product of the upper and the lower hooks of all boxes of
$\lambda$, multiplying by $j_\lambda$ replaces each hook in the denominator by the opposite
hook in the numerator. In this guide the value $`[D]_\alpha`$ is therefore the product of the
chosen hooks on the boxes of $\mu$ and $\nu$ and the opposite hooks on the boxes of $\lambda$.
The weight $\mathrm{wt}(D)$ is the number of L boxes in $\mu$ and $\nu$ minus the number in
$\lambda$.

**Conjecture 8.5, restated** (*Revisited*, [Conjecture 1.5, p. 3](https://arxiv.org/pdf/2401.01582v3#page=3)).
If $c_{T}=1$, then there is a Stanley diagram $D$ of weight zero with
$`g_{\mu\nu;\lambda}=[D]_\alpha`$.

Weight zero means that $|\lambda|$ of the $2|\lambda|$ hooks in $`[D]_\alpha`$ are upper, so
this is equivalent to Stanley's statement. Lean proves the equivalence
(`stanley1989_conj_8_5_c1_hook_product_iff_mickler_2401_01582v3_conj_1_5_c1_diagram_exists`).

For $c_{T}>1$, Stanley considered whether $g_{\mu\nu;\lambda}$ is a sum of $c_{T}$ products of
this form, each possibly multiplied by a power of $\alpha$, and gave a counterexample
([p. 114](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=39)). *Revisited* allows any
number of diagrams, with integer coefficients that can be negative. A **Stanley sum** is a
linear combination $`\sum_D c_D D`$ of Stanley diagrams for $T$ with integer coefficients. Its
value is $`\sum_D c_D[D]_\alpha`$ and its weight is $`\sum_D c_D\,\mathrm{wt}(D)`$.

**General structure conjecture** (*Revisited*, [Conjecture 1.7, pp. 3–4](https://arxiv.org/pdf/2401.01582v3#page=3)).
For every triple $T$, the pairing $g_{\mu\nu;\lambda}$ is the value of a Stanley sum of weight
zero.

This conjecture is open. [Jack Stanley sums](#jack-stanley-sums) describes a conditional proof
in Lean of part of it.

The Macdonald version of these statements uses the integral Macdonald polynomials, also written $J_\lambda$, and
the **Macdonald coefficient** $G_{T}=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}$. The upper
hook is $1-q^{a+1}t^{\ell}$ and the lower hook is $1-q^{a}t^{\ell+1}$, and $J_\lambda$ is
again the monic polynomial $P_\lambda$ times the lower hooks of its boxes. Write
$`[D]_{q,t}`$ for the value of $D$ with these hooks. Here the weight condition is automatic. If
$`G_{T}=[D]_{q,t}`$, then $D$ has weight zero (`SymFun.weight_eq_zero_of_macPair_eq_value`).
In a Stanley sum for Macdonald hooks we allow Laurent polynomials as coefficients.

**Ben Dali and D'Adderio's Conjecture 3** (*Macdonald characters from a new formula for
Macdonald polynomials*, [arXiv:2404.03904v2, §5.2.2, pp. 18–19](https://arxiv.org/pdf/2404.03904v2#page=19)).
Divide each integral Macdonald polynomial $J_\rho$ by $(1-t)^{|\rho|}$, as in their (35)–(36), and set
$q=1+\alpha\gamma$ and $t=1+\gamma$. The same coefficient for the normalized polynomials, the
normalized Macdonald coefficient, is a polynomial in $\alpha$ and $\gamma$ with nonnegative
integer coefficients. Its constant term in $\gamma$ is the Jack pairing, so the
conjecture implies Conjecture 8.3.

## How the geometry was found

**Windowing.** The work began with the spectral theory of the Nazarov–Sklyanin Lax
operator, developed with Moll. It gave an identity that constrains Jack
Littlewood–Richardson coefficients, and with Alexandersson we used it to compute every
coefficient in which $\lambda$ is the union of $\mu$ with a rectangle. We then saw that the
answer follows from a theorem of Cai and Jing together with a conjectural property we call
windowing.

**Factorization.** The next input was the factorization theorem of King, Tollu and
Toumazet (*Factorisation of Littlewood–Richardson coefficients*, J. Combin. Theory Ser. A
116 (2009), Theorem 1.4; KTT below). For a set
$`I=\{i_1 < \dots < i_r\}`$ of row indices, let $p(I)$ be the partition with parts $i_n-n$.
Sets $I$, $J$ and $K$ of the same size form an essential Horn triple when
$`c^{p(K)}_{p(I)p(J)}=1`$. Suppose $I$, $J$ and $K$ are such sets of rows of $\mu$, $\nu$
and $\lambda$, and the rows in $I$ and $J$ have the same total length as the rows in $K$.
KTT prove that $`c_{T}`$ is then the product of the coefficient of the triple formed by these
rows and the coefficient of the triple formed by the remaining rows. KTT factorization
therefore reduces the coefficient of a triple to the coefficients of two smaller triples.
*Revisited* (§4, Conjecture 4.4) conjectures that, under some restrictions, the Jack
coefficients factor in the same way.

A **window** of a triple $T$ is a larger triple $W$ that reduces to $T$ by KTT
factorizations and by removing rows and columns that an input shares with the output, so
that each box of $T$ is also a box of $W$ (Mickler, *Hidden Structure of Jack
Littlewood–Richardson Coefficients*, §2.1; *Hidden Structure* below). Windowing predicts
that the coefficient of $W$ is a product $F_W$ of hooks of the boxes of $W$ that are not
in $T$, the **exterior factor**, times an expression for the coefficient of $T$ evaluated at
the hooks that the boxes of $T$ have in $W$. *The Stanley Conjecture Revisited* starts
from the view that windowing is a substantial property. Throughout, we assumed that
Conjecture 8.5 holds.

**The Petersen symmetry.** Most of that study concerned
$T_\star=((2,1),(2,1);(3,2,1))$, the smallest triple with $c_{T}>1$ (here $c_{T}=2$). We also call
it the Petersen triple or, because of the shape of its output, the staircase triple. For two
families of windows $W$ of $T_\star$, each with seven parameters
([drawn below](#the-seven-parameter-window-families)), we fitted Stanley sums

```math
g_W = F_W \sum_D c_D\,[D]_W
```

to the coefficients, solving for the integers $`c_D`$. Here $D$ runs over Stanley diagrams
for $`T_\star`$, and $`[D]_W`$ is the value of $D$ at the hooks that the boxes of $`T_\star`$ have
in $W$. The answer has 26 terms
([the 26-term sum](#micklers-26-term-petersen-sum)). They are a reference
diagram and the diagrams obtained from it by one or two of ten flips, where a flip
exchanges U and L on three boxes. The ten flips are the vertices of the Petersen graph, the
fifteen double flips that occur are its edges, and the multipliers are $7$, $-2$ and $1$.
Each flip has a hook, and across the two families the ten hooks of the flips are linear functions
of five of them and $\alpha$. The Stanley sum therefore defines a polynomial of degree ten
in six variables. We call it the **window polynomial**; *Hidden Structure* (§2) calls it the
Jack Littlewood–Richardson polynomial. The automorphism group $`S_5`$ of the Petersen graph
permutes the flips and preserves the Stanley sum (November 2025).

**From $S_5$ to Gr(3,6).** Two further reflections enlarge the symmetry group of the
window polynomial to $S_6\times ℤ_2$ (*Hidden Structure*, [Lemma
5.12](https://arxiv.org/pdf/2605.10608v1#page=33); December 2025 to January 2026). The
Stanley sum is not invariant under the larger group. The elements outside $S_5$ send it to
other Stanley sums, and each of these sums also gives the coefficient. This suggested looking for
a variety with a torus action whose Weyl group is $S_6\times ℤ_2$, whose
equivariant class is the window polynomial, and whose degenerations give the different
Stanley sums.

The group $S_6\times ℤ_2$ is the automorphism group of the Johnson graph $J(6,3)$.
Its vertices are the three-element subsets of $`\{1,\dots,6\}`$, and two subsets are adjacent
when they share two elements. The same subsets index the weights of
$\bigwedge^3ℂ^6$, and two weights differ by a root exactly when their subsets are
adjacent. This led to the Grassmannian Gr(3,6), whose Plücker coordinates are the
coordinates of $\bigwedge^3ℂ^6$. The **multidegree** of a cone stable under a
torus is its equivariant cohomology class, written as a polynomial in the torus weights. Up
to sign, the window polynomial is the multidegree of the affine cone over Gr(3,6), which
has dimension ten in a space of dimension twenty. Permuting the six elements gives $S_6$, and
exchanging each subset with its complement gives $ℤ_2$.

**Congruences.** A pivot moves one box of a partition from one row to a shorter row, and
the move determines a hook, the pivot hook. In parallel with the work above, the
computations for *Revisited* showed large rational functions simplifying modulo single
hooks. *Hidden Structure* conjectured that the coefficients of two triples related by a
pivot agree modulo the pivot hook, after a normalization, and Mickler, *Congruences of
shifted Jack Littlewood–Richardson coefficients* (*Congruences* below), proves these pivot
congruences. *Congruences* also suggests that they come from the projective lines joining
torus-fixed points of Hilbert schemes of points in the plane.

**A matrix variety for $\nu=(2,1^k)$.** From June 2026 we looked for the same structure for
$\nu=(2,1^k)$. Suppose that $\lambda/\mu$ is a vertical strip in $n$ columns, that is, it
has at most one box in each row and its boxes occupy exactly $n$ columns. We arranged the
hooks that vary with the window into an $n\times n$ matrix of tropical rank one, which means
that its entries are sums $a_i+b_j$. Its symmetry group is $(S_n\times S_n)\rtimes ℤ_2$.
This suggested a variety of matrices with an action of $GL_n\times GL_n$, which we then
found.

**The union correspondence.** Since the work on *Congruences* we had expected a union
correspondence to lie behind these examples. On 6 December 2026, in a conversation with
Claude, we took up the union correspondence that Grojnowski defined on the Hilbert schemes
of points of a surface. Grojnowski's union theorem made it the most likely candidate for
the variety we were looking for. By his theorem, the class of the union correspondence induces the
product of symmetric functions, so each Littlewood–Richardson coefficient should be an
invariant of the correspondence at the torus-fixed point of its triple
([the K-theoretic Grojnowski union theorem](#the-k-theoretic-grojnowski-union-theorem)). With
the union correspondence these examples became instances of one construction, described
next. Up to a factor of affine space, its tangent cone at $T_\star$ is the cone over
Gr(3,6), and its tangent cones for $\nu=(2,1^k)$ are the matrix varieties. We conjecture
that KTT factorization also has a geometric form there (GKTT, stated in
[the next section](#the-geometry-the-union-correspondence)), which is open.

**The flow polytope.** On 12 and 13 December 2026, the lattice-point kernel that Mickler's
manuscript uses for ν = (2,1^k) led to a polytope for every triple. A signed sum over its
lattice points gives every Macdonald coefficient, and up to a monomial the same sum is the
K-polynomial of the tangent cone. So the polytope gives a combinatorial route to the
geometry of the union correspondence ([the flow polytope of a triple](#the-flow-polytope-of-a-triple)).

## The geometry: the union correspondence

Write $H_n$ for the Hilbert scheme of $n$ points in $ℂ^2$ and set $N=|\lambda|$.
Two subschemes with disjoint supports determine a third, their union. The closure of the
graph of this map is the **union correspondence**

$$ 𝔏\subset H_{|\mu|}\times H_{|\nu|}\times H_N. $$

The torus that scales the two coordinates of the plane acts on $H_n$, and its fixed points
are the monomial ideals, one for each partition of $n$. The ideals of $\mu$, $\nu$ and
$\lambda$ give a fixed point $I_{T}$ of the product. Let $V_{T}$ be the tangent space of the
product at $I_{T}$, and let $`\mathrm{TC}_{T}\subset V_{T}`$ be the tangent cone of
$𝔏$ at $I_{T}$. Each box of each partition contributes two coordinates to $V_{T}$,
whose torus weights correspond to its upper and lower hooks.

The tangent cone $`\mathrm{TC}_{T}`$ is taken in the scheme-theoretic sense. In Haiman's chart
centred at $I_{T}$ ([Haiman, Proposition 2.1](https://math.berkeley.edu/~mhaiman/ftp/hilb-qtcat/discrete-math.pdf#page=6)), its ideal is generated by the lowest-degree homogeneous parts of all
polynomials vanishing on $𝔏$ in that chart. If $I_{T}$ is off the correspondence,
this ideal contains 1 and the cone is empty. See [`UnionChart.lean`](StanleyConj/UnionChart.lean).

**The K-theoretic Grojnowski union theorem.** Write $n(\rho)=\sum_{i\ge 1}(i-1)\rho_i$ and
$\rho'$ for the transpose of $\rho$. Matching the fixed point of each partition $\rho$ with
$`(-1)^{|\rho|}q^{-n(\rho')}t^{-|\rho|}J_\rho`$ turns convolution along $𝔏$ into
multiplication of symmetric functions. This is Grojnowski's union theorem in equivariant
K-theory, and the result is his ([below](#the-k-theoretic-grojnowski-union-theorem)). It makes
the Macdonald coefficients invariants of the cone. The equivariant
K-polynomial of the cone, the numerator of the torus-graded Hilbert series of its
coordinate ring, gives the Macdonald coefficient,

```math
G_T(q,t) = (-1)^N q^{n(\mu')+n(\nu')}\, t^{n(\lambda)+N}\, 𝒦_{V_T}(\mathrm{TC}_T)(q,t^{-1}),
```

and its multidegree, with the weights of $x$ and $y$ set to $\alpha$ and $-1$, gives the
Jack pairing,

```math
g_{\mu\nu;\lambda}(\alpha) = (-1)^N\, [\mathrm{TC}_T]_{V_T}(\alpha,-1).
```

Both formulas hold for every triple with $|\mu|+|\nu|=|\lambda|$. Lean calls the
Macdonald formula at points of $𝔏$ Claim K. Off $𝔏$ the cone is empty,
and the companion statement is $G_{T}=0$. Lean proves without `sorry` that Claim K and this
vanishing together are equivalent to the K-theoretic Grojnowski union theorem
([`TangentSpaceProof.lean`](StanleyConj/TangentSpaceProof.lean)), and proves the theorem up
to two theorems of Haiman ([the K-theoretic Grojnowski union theorem](#the-k-theoretic-grojnowski-union-theorem) below).
[The derivation of Claim K](notes/grojnowski_union/k_theoretic_union_theorem.md#from-the-theorem-to-claim-k) obtains the sign and the two powers from the
fixed classes and the output norm. The
[examples for outputs (2) and (3)](notes/grojnowski_union/k_theoretic_union_theorem.md#example-with-a-positive-sign)
compute both tangent spaces and the resulting hook products. The vanishing off $𝔏$
([`UnionCorr.offUnionVanish`](StanleyConj/UnionFKOffUnion.lean)) has a separate argument.
When $I_T$ is off $𝔏$, some defining equation of $𝔏$ has a nonzero constant term in the
chart centred at $I_T$. This equation is invertible near $I_T$, so the local ring of $𝔏$
there is zero.

The Jack formula (`UnionCorr.unionJack`) has an independent proof, from the cohomological
form of the theorem described [below](#the-k-theoretic-grojnowski-union-theorem). Its Lean
proof has [two admissions](StanleyConj/UnionJackTheorem.lean). The first is the product
formula for the classes of the closures of the strata of $H_n$, the loci on which the
support has given multiplicities. Costello and Grojnowski state it, and Theorem A.2 of our
unpublished note on the union correspondence (`union_correspondence_note.tex`, 7 December
2026; the union note below) proves it. The second is Nakajima's fixed-point formula for Jack
polynomials, which Theorem A.6 of the union note translates. The Jack formula reduces the
geometric case of the proof for $\nu=(2,1^k)$ to the positivity of a multidegree.

In the [Lean statements](StanleyConj/UnionConjectures.lean), the cone invariants are computed
in the ambient chart coordinate space rather than in $V_{T}$. The Jack pairing side therefore
includes the multidegree of $V_{T}$ in that space, and the Macdonald coefficient side includes its
K-polynomial.

**Geometric KTT factorization.** In October we conjectured a geometric form of KTT
factorization, which we call GKTT, and in December we stated it precisely. Let $(I,J,K)$ be
an essential Horn triple as above. GKTT says that $I_{T}$ lies on $𝔏$ exactly when
the corresponding points of the two smaller triples lie on their union correspondences. In
that case it says that $`\mathrm{TC}_{T}`$ is linearly isomorphic to the product of the
tangent cones of the two smaller triples. After products with affine spaces, the isomorphism
respects the torus weights once they are shifted by the grading of a one-parameter group
that preserves the cone. GKTT is open. Lean states it from our unpublished notes as
`UnionCorr.KTT.KTTStatement` and proves
no case of it.

**Stanley diagrams and Stanley sums.** A Stanley diagram corresponds to the coordinate
subspace of $V_{T}$ on which, for every box, the coordinate whose weight is the hook in
$[D]$ vanishes. The value $[D]$ is the class of this subspace. A generic weight vector on
the coordinates of $V_{T}$ degenerates the cone to a union of coordinate subspaces with
multiplicities. When these subspaces come from Stanley diagrams, the class of the cone
becomes a Stanley sum. The weight vectors giving the same degeneration form a
**chamber**. For $T_\star$ an exact computation identifies the 26-term sum with one
chamber, with multiplicities 7, 2 and 1. The coefficients 7, $-2$ and 1 of the sum are
these multiplicities times $(-1)^d$, where $d$ is the number of boxes at which the diagram
differs from the reference diagram. In Lean the chamber
identification is a hypothesis ([chambers](#stanley-sums-of-chambers)).

**The geometric proof of Conjecture 8.3 for $\nu=(2,1^k)$.** After two products of hooks,
the exterior and observer factors, are removed, a monomial degeneration of the matrix
variety writes the Jack pairing as a sum of products of hooks with positive multiplicities
([the proof](#conjecture-83-for-ν--2-1k)).

### The K-theoretic Grojnowski union theorem

**Grojnowski's result, proved in Lean up to two cited results.** A class here is a finitely supported function on
partitions with values in $ℚ(q,t)$. It records the restrictions to the torus-fixed
points of a class in the equivariant K-theory of the Hilbert schemes. The class
$\delta_\rho$ of the point $I_\rho$ has the value $E_\rho$ at $\rho$ and the value zero
elsewhere, where $E_\rho$ is the cotangent Euler factor, a product over the boxes of $\rho$
([formula](notes/grojnowski_union/k_theoretic_union_theorem.md#the-statement)). Convolution along $𝔏$, written $a\star b$
(`corrProdK`), pulls the two classes back to $𝔏$ and pushes the result forward to
the output Hilbert scheme. The map $\iota$ (`toSymK`) sends $\delta_\rho$ to
$n_\rho J_\rho$, where $`n_\rho=(-1)^{|\rho|}q^{-n(\rho')}t^{-|\rho|}`$. The K-theoretic Grojnowski union theorem
says that for all classes $a$ and $b$,

```math
\iota(a\star b)=\iota(a)\,\iota(b).
```

The result is Grojnowski's, not ours. He announced it in cohomology in 1996. In *Instantons
and affine algebras I: the Hilbert scheme and vertex operators*, Math. Res. Lett. 3 (1996),
§3, Theorem 2, he states
without proof that the class of the union correspondence defines a product on the
cohomology of the Hilbert schemes of a surface, and in other cohomology theories. Costello and Grojnowski restate it in
[arXiv:math/0310189v1](https://arxiv.org/abs/math/0310189v1), Theorem 6.1.1. For the plane,
with the fixed points identified with Jack polynomials, this is the **Grojnowski union
theorem**, Statement F of the union note, which Lean proves as `UnionCorr.statementF` from
the two admissions of the Jack formula above. The theorem of this section is the same
statement in equivariant K-theory, which the cohomological statement suggests, and we do
not claim it as ours. Grojnowski's Theorem 2 already gives a Hopf algebra structure on the
topological K-theory of the Hilbert schemes of a projective surface, but it does not
identify the product with multiplication of symmetric functions. As far as our searches
found, the union note is the first place where this K-theoretic form is
written down. The note, Appendix F, and the Lean files (`UnionFK*`) call it Statement
$F_K$.
[Grojnowski's theorem and the K-theoretic version](notes/grojnowski_union/k_theoretic_union_theorem.md#grojnowskis-theorem-and-the-k-theoretic-version)
compares the two and lists the searches of the literature.

#### How the K-theoretic theorem is proved

1. **One triple at a time.** Both sides are bilinear, so it suffices to take
   $`a=\delta_\mu`$ and $`b=\delta_\nu`$. Write $`K^\vee_{T}`$ for the K-polynomial of
   $`\mathrm{TC}_{T}`$ divided by that of $`V_{T}`$, evaluated at $`(q,t^{-1})`$. The
   coefficient of $`J_\lambda`$ in $`\iota(\delta_\mu\star\delta_\nu)`$ is a monomial times
   $`K^\vee_{T}/E_\lambda`$. In $`\iota(\delta_\mu)\iota(\delta_\nu)`$ it is $`n_\mu n_\nu`$ times the
   coefficient of $`J_\lambda`$ in $`J_\mu J_\nu`$. Lean proves that the two agree at every
   triple with $`|\mu|+|\nu|=|\lambda|`$
   ([`UnionCorr.coefK_eq_shiftedLR`](StanleyConj/UnionFKTheorem.lean#L49)). By
   Proposition C.2 of the union note, this equality is equivalent to Claim K
   together with the vanishing off $`𝔏`$, and it implies multiplicativity.
2. **Empty inputs.** If an input is empty, $`𝔏`$ is a diagonal and both coefficients
   are Kronecker deltas ([`UnionFKDiagonal.lean`](StanleyConj/UnionFKDiagonal.lean)).
3. **One trace, two computations.** Otherwise let $`R_{T}`$ be the local ring of $`𝔏`$
   at $`I_{T}`$, a module over the local ring of the product. The torus acts on the groups
   $`\mathrm{Tor}_i(R_{T},ℂ)`$, the derived fibre at $`I_{T}`$. Write
   $`\mathrm{Tr}_{\mathrm{Tor}}`$ for the alternating sum of their torus traces. Steps 5 and 6
   compute it in two ways.
4. **A resolution from ordered points.** A point of the isospectral Hilbert scheme is a
   point of $`H_n`$ together with an ordered list of the points of its support, repeated
   according to multiplicity. The map to $`H_n`$, the ordered cover, has degree $`n!`$. It is
   flat because Haiman's Theorem 1 makes its source Cohen–Macaulay. On an open set of
   Haiman's charts where the coordinate rings of the ordered covers of the inputs and the
   output, the ordered algebras, are free modules, the invariants of the Koszul complex of the
   diagonal of the ordered plane under the permutations of the points of each input form a
   free resolution of
   $`R_{T}`$ ([ordered complex](StanleyConj/UnionFKLocalRestriction.lean)). This holds also
   at points where the two input supports meet.
5. **The tangent cone computes the trace.** The K-polynomial of $`\mathrm{TC}_{T}`$ is
   determined by the torus traces on the jets $`R_{T}/𝔪^{n}`$. The same
   finite differences, applied to the jet traces of the resolution and of the cone,
   show that $`\mathrm{Tr}_{\mathrm{Tor}}`$ times the K-polynomial of $`V_{T}`$ is the
   K-polynomial of $`\mathrm{TC}_{T}`$. Thus $`\mathrm{Tr}_{\mathrm{Tor}}=K^\vee_{T}`$
   ([jet comparison](StanleyConj/UnionFKJetComparison.lean)).
6. **Macdonald polynomials compute the trace.** At $`I_{T}`$ the resolution becomes a complex
   built from the fibres of the ordered cover over $`I_\mu`$, $`I_\nu`$ and $`I_\lambda`$. The
   fibre over $`I_\rho`$ is an algebra of dimension $`|\rho|!`$ with actions of the torus and
   the symmetric group, and its Frobenius series records both. By Hopf's trace formula the
   alternating trace on homology equals that on the terms. Averaging over the input
   permutations turns it into a Hall pairing of the three Frobenius series. Haiman's
   Theorem 2 identifies each Frobenius series with a modified Macdonald polynomial, and the
   pairing becomes $`n_\mu n_\nu t^{-n(\lambda)}G_{T}`$
   ([Hall comparison](StanleyConj/UnionFKHallComparison.lean)).
7. **Compare.** Equating steps 5 and 6 gives Claim K at $`T`$
   ([pointwise comparison](StanleyConj/UnionFKDerivedRestriction.lean)). Off $`𝔏`$,
   a defining equation is a unit near $`I_{T}`$. Then $`R_{T}`$ and all its Tor groups vanish,
   the cone is empty, and the Hall computation gives $`G_{T}=0`$
   ([`UnionCorr.offUnionVanish`](StanleyConj/UnionFKOffUnion.lean#L96)).

Only Haiman's two theorems are admitted: flatness in step 4 and the Frobenius series in
step 6. The [main note](notes/grojnowski_union/k_theoretic_union_theorem.md#how-the-theorem-is-proved)
and the [affine calculations](notes/grojnowski_union/affine_calculations.md) give the details.

#### Lean declarations for the K-theoretic theorem

| Result | Lean declaration | Cited inputs |
| --- | --- | --- |
| The alternating Tor trace equals $`K^\vee_{T}`$ (step 5) | [`UnionCorr.UnionResolutionChart.torEuler_eq_corrRestrK`](StanleyConj/UnionFKJetComparison.lean) | Haiman, Theorem 1 |
| Equality of the two coefficients of step 1 | [`UnionCorr.coefK_eq_shiftedLR`](StanleyConj/UnionFKTheorem.lean) | Haiman, Theorems 1 and 2 |
| Claim K at every triple with $`\lvert\mu\rvert+\lvert\nu\rvert=\lvert\lambda\rvert`$, on or off the correspondence | [`UnionCorr.unionMacAll`](StanleyConj/UnionFKTheorem.lean#L60) | Haiman, Theorems 1 and 2 |
| Claim K at triples on the correspondence | [`UnionCorr.unionMac`](StanleyConj/UnionFKTheorem.lean#L70) | Haiman, Theorems 1 and 2 |
| Vanishing of the Macdonald coefficient off the correspondence | [`UnionCorr.offUnionVanish`](StanleyConj/UnionFKOffUnion.lean#L96) | Haiman, Theorems 1 and 2 |
| Multiplicativity | [`UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_holds`](StanleyConj/UnionFKTheorem.lean) | Haiman, Theorems 1 and 2 |

Both transitive admissions are results of Haiman.

1. [Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*, Theorem 1 and §5.1](https://arxiv.org/pdf/math/0010246v2#page=57)
   gives flatness of the ordered cover. [Lean statement](StanleyConj/UnionProcesiFreeOpen.lean).
2. [Haiman, §3.9, equations (53), (55)–(56) and Theorem 2](https://arxiv.org/pdf/math/0010246v2#page=22)
   gives the Frobenius character of the monomial fibre. [Lean statement](StanleyConj/UnionFKHaimanCited.lean).

#### The union correspondence is Gorenstein

**Proved, up to cited results.** For two positive input sizes summing to the output
size N, [`UnionCorr.Isospectral.union_isGorensteinRing`](StanleyConj/UnionGorensteinRing.lean)
proves that the quotient by `unionIdeal`, the ideal of $𝔏$ in a chart, is Gorenstein on every
product of Hilbert charts. The conclusion uses `Dualizing.IsGorensteinRing` from Axiom Math Stacks.
It holds at every prime of the union, including singular points.
The theorem says nothing about the tangent cone.

At each such prime, the [ordered resolution](notes/grojnowski_union/gorenstein.md)
computes the last Betti number as the dimension of the kernel of the last
differential after reduction to the residue field. The multiplication
pairings identify this kernel with the dual of the zeroth homology of the
reduced complex, which is the residue field, so the last Betti number is
one. The proof uses
flatness and the perfect multiplication pairing on one ordered chart from
[Haiman, arXiv:math/0010246v2](https://arxiv.org/pdf/math/0010246v2#page=19),
Proposition 3.7.2, (38)–(39), p. 17, Proposition 3.7.3, pp. 17–18,
proof of Proposition 3.7.4, (44)–(45), and Theorem 1, p. 19.
Lean proves that the determinant pairing specializes to every field fibre
and that the two input signs multiply to the restriction of the output sign. The
Cohen–Macaulay and dimension calculations place the dualizing module in degree
$2N$ of the derived dual over the ambient chart. The
[general criterion](StanleyConj/UnionTypeOne.lean)
`UnionCorr.TypeOne.gorenstein_of_last_betti_one` has no admissions.

### Commutative algebra of the charts

The geometric proof of Conjecture 8.3 for $\nu=(2,1^k)$ uses the window germ theorem of our
unpublished note `window_germ_algebraic.tex` (Theorem 1.2). For a triple with $\mu\subseteq\lambda$
and $|\lambda|=|\mu|+|\nu|$, it identifies the tangent cone of $𝔏$ at $I_T$ with the product
of an affine space and the tangent cone of a smaller variety. Its Lean proof and the chart
lemmas of the union theorem use the commutative algebra of the Stacks Project, as formalized
in [Axiom Math’s Stacks](https://github.com/AxiomMath/Stacks/tree/012108f61d7f92a6ffc35ec3f263b6da5d438125).
Lemmas 4.1 and 4.2 below are lemmas of the window germ note. All of the applications below
have Lean proofs without admissions.

* For [Lemma 4.1](StanleyConj/WGADimLowerBound.lean), the lower bound on
  the local dimension comes from an affine domain over $ℂ$.
  Each maximal ideal has height equal to the transcendence degree of the
  domain ([00OS](https://stacks.math.columbia.edu/tag/00OS) and
  [00P0](https://stacks.math.columbia.edu/tag/00P0)). The number of
  generators of the maximal ideal of the local ring gives an upper bound
  by [00KQ](https://stacks.math.columbia.edu/tag/00KQ).
* In a regular local ring, a regular system of parameters is a regular
  sequence. The quotient by its first $c$ elements is a regular local
  domain of dimension $d-c$, where $d$ is the original dimension
  ([00NQ](https://stacks.math.columbia.edu/tag/00NQ) and
  [00NP](https://stacks.math.columbia.edu/tag/00NP)).
  Our [proof](StanleyConj/WGARegularLocal.lean) identifies the ideal of
  each initial segment of the ordered list with the span of the
  corresponding indexed parameters.
* For a flat local map of Noetherian local rings, a sequence regular on the
  closed fibre cuts out a flat quotient ([00MG](https://stacks.math.columbia.edu/tag/00MG)).
  [Lemma 4.2(iii)](StanleyConj/WGAFlatT1.lean) uses this flatness to transfer
  the nonzerodivisor condition.
* At a closed point of a finite type algebra over an algebraically closed
  field, regularity gives a [smooth principal neighbourhood](StanleyConj/WGASmoothAtRegular.lean)
  by [00TS, (1) ⇒ (4)](https://stacks.math.columbia.edu/tag/00TS).

For a finitely presented $R$-algebra $S$ and a maximal ideal $𝔭$
of $R$, the isomorphism $R/𝔭 \simeq \kappa(𝔭)$ identifies the
two presentations of the closed fibre used in
[the smoothness criterion](StanleyConj/WGAFlatStacks.lean):

$$ S/𝔭 S \simeq \kappa(𝔭) \otimes_R S. $$

At a prime of $S$ over $𝔭$, flatness over $R$ and smoothness
of the fibre at the corresponding point give smoothness over $R$
by [00TF](https://stacks.math.columbia.edu/tag/00TF). A smooth algebra
over a reduced ring is reduced ([033B](https://stacks.math.columbia.edu/tag/033B)),
which gives [Lemma 4.2(ii)](StanleyConj/WGAFlatT2.lean).

### Three-column symmetry

For $\nu=(2,1^k)$ and $\lambda/\mu$ a vertical strip in three columns, the matrix variety of
the geometric proof of Conjecture 8.3 is the cone over Gr(3,6). Its multidegree, `classP 3` in
Lean, is invariant under the $`S_6\times ℤ_2`$ substitutions of its six weight generators. In
the factorization of the Jack pairing in that proof
([Conjecture 8.3](#conjecture-83-for-ν--2-1k)), the factor $`P_C`$ is this multidegree
evaluated at the weights of the triple. It therefore agrees for triples whose weights are
related by these substitutions. Both statements are proved without `sorry`. Neither asserts
invariance of the full Jack coefficient ([`S6WeylInvariance.lean`](StanleyConj/S6WeylInvariance.lean)).

## Stanley's conjectures

### Conjecture 8.3 for `ν = (2, 1^k)`

**Proved without admissions.** For every `μ`, `λ` and `k ≥ 0`, the integral pairing
`⟨J_μ J_{(2,1^k)}, J_λ⟩_α` is a polynomial in `α` with coefficients in `ℕ`. We call the
triples with input $\nu=(2,1^k)$ the L family.
When $\lambda/\mu$ is a vertical strip in $n$ columns, the Littlewood–Richardson coefficient
is $c_{T}=n-1$, and otherwise $c_{T}\le 1$ (see [the hook matrix cone](notes/geometric_symmetries/hook_matrix_cone.md)).
The L family therefore contains triples with every positive value of $c_{T}$, for example
$\mu=(n-1,\dots,1)$, $\nu=(2,1^{n-2})$ and $\lambda=(n,\dots,1)$ with $c_{T}=n-1$. To our
knowledge, it is the first infinite family of triples with $c_{T}>1$ for which Conjecture 8.3
has been proved.
The [theorem](StanleyConj/Hook21Combined.lean#L42)
`UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds`
uses the [Macdonald proof](#macdonald-nonnegativity-for-ν--2-1k) only for vertical
strips in at least three columns, where $c_{T}\ge 2$. There the Macdonald proof shows that
the normalized Macdonald coefficient lies in $ℕ[\alpha,\gamma]$. Its constant term in
$\gamma$ is the integral Jack pairing, which therefore has nonnegative integer coefficients
([`SymFun.jack_nonneg_of_bdd`](StanleyConj/BddJackSpecialization.lean)).
In the other four cases, listed under [Five skew shapes](#five-skew-shapes), the Jack double
Pieri calculation suffices.
The [examples note](notes/hook_family/examples.md) gives the normalization and examples.

The [independent Jack theorem](StanleyConj/Hook21Target.lean#L99)
`UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_of_geometric_window` uses the same
case split and a geometric proof for the first case.

1. The double Pieri rule writes the pairing as `g_T = c_μ c_ν c'_λ g^P_T`, with
   `g^P_T = Σ_ρ ψ'_{ρ/μ} ψ'_{λ/ρ} − c_k [λ/μ vertical] ψ'_{λ/μ}` (`Hook21.jackPair_hook21`).
   Here `c_ρ` and `c'_ρ` are the products of the lower and of the upper Jack hooks of the
   boxes of `ρ`, and `ψ'` is the coefficient in the vertical Pieri rule for Jack polynomials.
   The sum runs over the `ρ` such that `ρ/μ` is a vertical strip of `k + 1` boxes and `λ/ρ`
   is one box. The bracket `[λ/μ vertical]` is 1 when `λ/μ` is a vertical strip and 0
   otherwise, and `c_k = (k + 2)α/(α + k + 1)`.
2. The shape of `λ/μ` determines which argument applies.
   * For a vertical strip in $n\ge 3$ columns, the [Jack link](StanleyConj/ZetaTarget.lean)
     `UnionCorr.Zeta.jackLink` writes the pairing as the exterior factor, a product of hooks
     of the boxes outside a set of core boxes, times the observer factor, $\alpha$ times
     $n-3$ lower hooks of $\nu$, times a signed multidegree $P_C$ of the matrix variety,
     where $C=n-1$. A monomial degeneration of the matrix variety writes $P_C$ as a sum of
     products of hooks with positive multiplicities.
   * For a two-column vertical strip, `Hook21.natPoly_twoCol` cancels
     the Pieri denominators against hooks. For a horizontal domino, two adjacent
     boxes in one row, with one box in each of `k` other rows, `Hook21.natPoly_domino` uses an
     explicit Stanley diagram. Both proofs have no admissions.
   * For a one-column vertical strip and all remaining shapes, the
     Pieri expression `g^P_T` vanishes, also without admissions.

All five admissions of this second proof occur in the geometric case. None assumes a case of Conjecture 8.3.

**Two are published results used as stated.** Knutson and Miller prove additivity and positivity of
[multidegrees](StanleyConj/GeoExternal.lean) in
[Theorems 1.7.1 and D](https://arxiv.org/pdf/math/0110058v3#page=17).
The [commutative algebra of the charts](#commutative-algebra-of-the-charts) is not admitted:
Lean proves it.

**Three are published results, admitted in a translation that uses arguments from our notes.**

* [Nested pairs in two charts](StanleyConj/WGANested.lean). Gangopadhyay, Rasul and Sebastian
  [prove irreducibility for a smooth projective surface](https://arxiv.org/pdf/2209.09003v2#page=8)
  in Theorem 3.8. The window germ note, Proposition 5.2, restricts to pairs supported in the
  affine plane. [Haiman's Proposition 2.1](https://math.berkeley.edu/~mhaiman/ftp/hilb-qtcat/discrete-math.pdf#page=6)
  gives the charts in which irreducibility becomes primeness of the vanishing ideal.
* [Product of stratum classes](StanleyConj/UnionJackTheorem.lean). Costello and Grojnowski
  [state the Fock space product](https://arxiv.org/pdf/math/0310189v1#page=18) in Theorems 6.1.1–6.1.2.
  Mozgovoy uses its equivariant form on Nakajima monomials in the
  [proof of Theorem 1.4](https://arxiv.org/pdf/2612.06115v1#page=8). The union note, Theorem A.2,
  proves the binomial formula for stratum closures. Lean admits its fixed-point restrictions.
* [Jack fixed-point formula](StanleyConj/UnionJackTheorem.lean).
  Nakajima gives the monic and integral forms in [Theorem 3.18 and the discussion after
  Corollary 3.20](https://arxiv.org/pdf/1401.6782v1#page=21). Proposition A.5 and Theorem A.6
  of the union note identify his map, after exchanging the coordinate weights, with the
  library's map from symmetric functions to classes (`psiMap`) composed with the twist
  $`p_k\mapsto\alpha\,p_k`$.

#### Five skew shapes

Fix $\mu=\nu=(2,1)$, so $k=1$. Each diagram shows a possible output $\lambda$.
The three plus signs mark $\lambda/\mu$, and $c$ denotes the Schur coefficient $c_{T}$.

![Single-column, two-column and three-column strips, a domino with one more box, and a row of three boxes](docs/hook-cases.svg)

In the first three diagrams the skew cells form a vertical strip. Each occupied
column gives one choice for the last box in the double Pieri rule. Subtracting
the vertical-strip term leaves $c=0,1,2$, respectively. The fourth diagram
allows only the right end of the domino as the last box. In the fifth, deleting
one box still leaves two in the same row. These counts explain the case split
in [`Hook21Target.lean`](StanleyConj/Hook21Target.lean). The third shape is the
[Petersen example](#micklers-26-term-petersen-sum).

These counts follow Lemma 2.3 of Mickler, *Macdonald Littlewood–Richardson coefficients
via congruences* (unpublished manuscript `wall_factorization_2.tex`, 7 December 2026,
pp. 1–2). Proposition 2.5 there gives the double Pieri formula.

### Stanley's Conjecture 8.5

**Proved, up to five cited results.** If $c_{T}=1$, then the integral Jack pairing
$g_{\mu\nu;\lambda}$ is a product of $2|\lambda|$ hooks, one for each box of $\mu$, $\nu$ and
$\lambda$, of which $|\lambda|$ are upper and $|\lambda|$ are lower. The same hook choices, with
Macdonald hooks, give the Macdonald coefficient $G_{T}$
([final theorems](StanleyConj/SmoothHornFinal.lean)).

The proof is constructive. The honeycomb rule determines the hook at each box from the three
partitions alone ([the canonical Stanley diagram](#the-canonical-stanley-diagram)). This is
stronger than Conjecture 8.5, which does not specify the hooks.

The theorems are in the namespace `UnionCorr.StanleySmooth`. Import
`StanleyConj.SmoothHornFinal` to use them.

| Result | Lean declaration |
| --- | --- |
| Statement (S): the union correspondence is smooth at the monomial point of every triple with Schur coefficient one | [`statementS_holds`](StanleyConj/SmoothHornFinal.lean#L29) |
| The Macdonald coefficient of such a triple is the value of a Stanley diagram | [`macdonald_c1_diagram_value_exists_holds`](StanleyConj/SmoothHornFinal.lean#L36) |
| [Stanley, Conjecture 8.5, (58), p. 111](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=36), with both hook counts | [`stanley1989_conj_8_5_c1_hook_product_holds`](StanleyConj/SmoothHornFinal.lean#L45) |
| One weight-zero diagram gives both the Jack pairing and the Macdonald coefficient | [`stanley_conj_8_5_macdonald_c1_common_diagram_exists_holds`](StanleyConj/SmoothHornFinal.lean#L51) |
| [Mickler, *The Stanley conjecture revisited*, v3, Conjecture 1.5, p. 3](https://arxiv.org/pdf/2401.01582v3#page=3) | [`mickler_2401_01582v3_conj_1_5_c1_diagram_exists_holds`](StanleyConj/SmoothHornFinal.lean#L60) |
| The canonical diagram $D_{T}$, defined by the honeycomb rule, gives the Jack pairing and the Macdonald coefficient | [`Honeycomb.honeycomb_formula`](StanleyConj/HoneycombProduct.lean#L162) |

**Statement (S).** If $c_{T}=1$, then $𝔏$ is smooth at $I_{T}$.

Lean proves (S) and, separately, that (S) implies Conjecture 8.5
([`stanley1989_conj_8_5_c1_hook_product_of_smoothness`](StanleyConj/StanleySmoothFinal.lean#L84)).
The implication uses only the two theorems of Haiman behind
[the K-theoretic Grojnowski union theorem](#the-k-theoretic-grojnowski-union-theorem).
The proof of (S) also uses three more published statements. Their Lean formulations appear
in the linked files.

| Published input | Use in the proof |
| --- | --- |
| [Fulton, v3, Theorems 11–12 and (18)](https://arxiv.org/pdf/math/9908012v3#page=14) | The [Horn criterion](StanleyConj/SmoothHornSupport.lean) gives Schur positivity of the triple and of the perturbed triples in the proof. |
| [Belkale, v1, Definition 2.4 and §3.5](https://arxiv.org/pdf/math/0511664v1#page=6) | The [flag sections](StanleyConj/SmoothHornSections.lean) detect transversality and give a space of dimension equal to the coefficient. |
| [Knutson, Tao and Woodward, v2, §6.1](https://arxiv.org/pdf/math/0107011v2#page=26) | [Stretching](StanleyConj/SmoothHornDilation.lean) all three partitions by the same factor preserves the condition $c_{T}=1$. |

#### Why (S) implies Conjecture 8.5

Each Hilbert scheme $H_n$ has a symplectic form. Write $\varepsilon_1$ and $\varepsilon_2$
for the characters by which the torus scales the two coordinates of the plane; the torus
scales the symplectic form by $\varepsilon_1+\varepsilon_2$. On $V_{T}$ we use the form
$\omega_\mu+\omega_\nu-\omega_\lambda$ built from the forms on the three factors. The two
coordinates of a box have weights that add up to $\varepsilon_1+\varepsilon_2$, and the
form pairs a coordinate of weight $w$ only with coordinates of weight
$\varepsilon_1+\varepsilon_2-w$. A subspace is Lagrangian when the form vanishes on it
and its dimension is half that of $V_{T}$, here $2N$.

1. **At a smooth point the cone is linear.** If $`𝔏`$ is smooth at $`I_{T}`$, then
   $`\mathrm{TC}_{T}`$ is the tangent space of $`𝔏`$ at $`I_{T}`$, a linear subspace
   of dimension $`2N`$ stable under the torus.
2. **The cone is Lagrangian.** The union correspondence is Lagrangian for this form
   (Grojnowski, *Instantons and affine algebras I: the Hilbert scheme and vertex
   operators*, Math. Res. Lett. 3 (1996), Lemma 1; Stroppel and Wehrhan, *Existence and
   orthogonality of stable envelopes for bow varieties*, arXiv:2312.03144v1,
   Proposition 7.4). Lean proves this at smooth points with no
   admitted results (`UnionCorr.StanleySmooth.tangentCone_lagrangian`).
3. **One hook for each box.** A torus-stable Lagrangian subspace of $`V_{T}`$ is cut out by
   linear equations whose weights are one of the two weights of each box. Its K-polynomial
   is therefore a product with one factor for each box, given by the upper or the lower
   hook of that box. Up to a signed monomial, this product is the value $`[D]`$ of a Stanley
   diagram $`D`$.
4. **Sign, monomial and weight.** The K-theoretic Grojnowski union theorem and steps 1–3 give
   $`G_{T}=\eta\,q^{i}t^{j}[D]`$ with $`\eta=\pm1`$ and integers $`i`$ and $`j`$. Two
   properties of the Macdonald coefficient remove the sign and the monomial.
   * *Inversion.* Inverting $`q`$ and $`t`$ multiplies $`G_{T}`$ by a monomial $`\kappa_{T}`$
     that depends only on the partitions (I. G. Macdonald, *Symmetric Functions and Hall
     Polynomials*, 2nd ed., VI (8.5), p. 353). It multiplies $`[D]`$ by
     $`\kappa_{T}(t/q)^{-\mathrm{wt}(D)}`$, because an upper and a lower hook of the same box
     give monomials that differ by $`t/q`$. Comparing the two sides gives $`j=-i`$ and
     $`\mathrm{wt}(D)=2i`$.
   * *Value at zero.* $`G_{T}`$ is a polynomial with value $`c_{T}=1`$ at $`q=t=0`$, and $`[D]`$ has
     value 1 there. On the line $`q=t`$ the monomial $`(q/t)^{i}`$ is 1, which gives
     $`\eta=1`$. On the line $`q=2t`$ it is $`2^{i}`$, which gives $`i=0`$.

   So $`G_{T}=[D]`$ and $`D`$ has weight zero.
5. **The Jack limit.** Specializing the Macdonald identity gives
   $`g_{\mu\nu;\lambda}=[D]_\alpha`$. A diagram of weight zero has $`N`$ lower hooks among its
   $`2N`$ boxes, so the other $`N`$ hooks are upper. This is Conjecture 8.5.

So smoothness gives a product because the cone becomes linear, and the Lagrangian property
gives exactly one hook for each box. These steps prove that the diagram $D$ exists. The
honeycomb rule constructs a diagram $D_{T}$ with the same value from the three partitions
([the canonical Stanley diagram](#the-canonical-stanley-diagram)).
In Lean, the [smooth-point comparison](StanleyConj/StanleySmoothFinal.lean) gives the
Macdonald diagram, and the [Jack limit](StanleyConj/MacStanleyC1.lean#L258) gives the hook
product and both counts.

#### How (S) is proved

GPT Astra 6.2 and Claude Opus 5.5 found the proof of (S). The
[proof note](notes/stanley_8_5/smoothness_and_8_5.md) gives the details and a
[guide to the Lean proof](notes/stanley_8_5/smoothness_and_8_5.md#reading-the-lean-proof).
If one input is empty, $𝔏$ is a diagonal and is smooth.

* **Isotropy suffices.** A subspace of $`V_{T}`$ on which the form vanishes has dimension at
  most $`2N`$, and $`𝔏`$ has dimension $`2N`$. So $`𝔏`$ is smooth at $`I_{T}`$
  once the form vanishes on its Zariski tangent space there.
* **Horn inequalities.** For sets of rows $`I`$, $`J`$ and $`K`$ of the same size with
  $`c^{p(K)}_{p(I)p(J)} > 0`$, the Horn inequality says that the rows of $`\lambda`$ in $`K`$
  have total length at most that of the rows of $`\mu`$ in $`I`$ and $`\nu`$ in $`J`$. By Fulton's
  theorem, $`c_{T}>0`$ exactly when all these inequalities hold. An inequality is tight when
  equality holds, as in KTT factorization. If both inputs are nonempty and $`c_{T}=1`$, some
  tight inequality shows that translating the two subschemes relative to each other in one
  coordinate direction is not tangent to $`𝔏`$. Finding this inequality uses
  Belkale's flag sections and the theorem of Knutson, Tao and Woodward that stretching
  a triple preserves $`c_{T}=1`$.
* **Splitting the support.** If two tangent vectors at $`I_{T}`$ had nonzero pairing, a
  polynomial vector field would move such a pair to a point of $`𝔏`$ whose support
  splits into two groups. Near that point $`𝔏`$ is a product of two smaller union
  correspondences.
* **[Induction](notes/stanley_8_5/smoothness_and_8_5.md#4-smoothness-and-stanleys-product).** The two smaller triples have positive Schur coefficients, each at most
  $`c_{T}=1`$ by an inequality of Gutschwager, so both coefficients are one. By induction on
  $`|\lambda|`$ the form vanishes on their tangent spaces, and the pairings add, which
  contradicts the nonzero pairing. The induction runs over all points of $`𝔏`$ in a
  chart that are fixed by scaling the first coordinate, not only over monomial points.

Two geometric facts used above have Lean proofs without admissions.

| Result | Lean name | Status |
|---|---|---|
| At a smooth point of the correspondence with matching sizes, the tangent cone is Lagrangian of dimension $2\lvert\lambda\rvert$ | `UnionCorr.StanleySmooth.tangentCone_lagrangian` | Proved |
| At a point on the correspondence with matching sizes, the local dimension is at least $2\lvert\lambda\rvert$ | `UnionCorr.StanleySmooth.unionDimLowerBound` | Proved |

#### The power-sum presentation over a field of characteristic zero

The library writes symmetric functions as polynomials in the power sums. This section
identifies that presentation with the symmetric functions of Axiom Math's library, which
defines the Schur functions and Littlewood–Richardson coefficients used here.

For the Jack and Macdonald functions we use $\text{SymFun}(F) := F[p_1,p_2,\ldots]$,
with $F=ℚ(\alpha)$ or $F=ℚ(q,t)$. [Axiom Math](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L4810-L4814)
defines $\Lambda_{F}$ as the ring of bounded-degree symmetric series in the variables $x_i$.
For every field $F$ of characteristic zero,
[`SymFun.seriesEquiv F`](StanleyConj/SymFunComparison.lean) is the $F$-algebra isomorphism

$$ \Phi_{F}: F[p_1,p_2,\ldots]\longrightarrow\Lambda_{F},\qquad p_k\longmapsto\sum_{i\geq 0}x_i^k. $$

It preserves the Hall scalar product and sends the Jacobi–Trudi determinant
to the Schur function defined by semistandard tableaux. For a partition $\rho$
with $m_k$ parts of size $k$, put $p_\rho:=\prod_k p_k^{m_k}$ and
$z_\rho:=\prod_k k^{m_k}m_k!$. The inverse is determined by
[`SymFun.coeff_seriesEquiv_symm`](StanleyConj/SymFunComparison.lean).

```math
[p_\rho]\,\Phi_{F}^{-1}(f)=\frac{\langle\Phi_{F}(p_\rho),f\rangle_{\text{Hall}}}{z_\rho}.
```

#### Classical Littlewood–Richardson coefficients

The definition [`lrCoeff μ ν lam`](StanleyConj/Schur.lean) is
[`EnumerativeCombinatorics.lrCoeff lam μ ν`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L5228).
We put the two inputs first. Over ℚ, [`lrCoeff_eq_hallForm`](StanleyConj/SchurComparison.lean)
recovers the pairing used for the Jack and Macdonald specializations.

```math
c^\lambda_{\mu\nu}=\langle s_\mu s_\nu,s_\lambda\rangle=\#\{\text{LR tableaux of shape }\lambda/\mu\text{ and content }\nu\}.
```

The [tableau count](StanleyConj/SchurLittlewoodRichardson.lean#L39) uses Stanley,
*Enumerative Combinatorics*, Vol. 2 (1999), Theorem A1.3.3, p. 432.
The Hall isometry sending each Schur function to the one indexed by its
conjugate proves [simultaneous conjugation](StanleyConj/SchurLittlewoodRichardson.lean#L55).
For two triples with positive coefficients, fix a Berenstein–Zelevinsky pattern of the
second.
Addition of this pattern [injects](StanleyConj/SchurLittlewoodRichardson.lean#L139)
the patterns of the first into those of the componentwise row sum
(Stanley, Theorem A1.3.11, p. 437). Conjugating gives the
[row-union inequality](StanleyConj/SmoothHornInduction.lean) used in the induction.
These results have no admissions.

#### Six hooks and the Jack limit

Take $T=((1),(2);(2,1))$ as in R. Mickler, *Macdonald Littlewood–Richardson
coefficients via congruences* (`wall_factorization_2.tex`, 7 December 2026,
Definition 2.6, p. 3, and Example 8.1, pp. 50–51). In its Stanley diagram the input $(1)$ has
the hook choice U, and the input $(2)$ has U and then L. The output has U on both boxes of its
bottom row and L above. The diagram has weight zero because the inputs and the output each have
one L.

For the Macdonald coefficient, reverse the hook choices on the output. The picture shows the
**factors after this reversal**. Each arrow gives the Jack limit of one
Macdonald hook divided by $1-t$.

![Six factors in French notation. The two inputs give U, U, L and the output gives L, L, U.](docs/six-hooks.svg)

For a box with arm $a$ and leg $\ell$, the upper Macdonald hook is
$1-q^{a+1}t^\ell$ and the lower one is $1-q^a t^{\ell+1}$.
For example, the bottom-left output cell has $a=\ell=1$. Its lower hook
is $1-qt^2$. Multiplication over all six cells gives the Macdonald coefficient

$$ G_{T}(q,t) := \langle J_{(1)}\cdot J_{(2)},J_{(2,1)}\rangle_{q,t} = (1-q)^2(1-t)^2(1-q^2)(1-qt^2). $$

Use [Ben Dali and D'Adderio, v2, equations (35)–(36) and Conjecture 3](https://arxiv.org/html/2404.03904v2#S5.SS2)
with $q=1+\alpha\gamma$ and $t=1+\gamma$. Cancelling one factor of $1-t$
per cell gives

$$ \frac{G_{T}(1+\alpha\gamma,1+\gamma)}{\gamma^6} = \alpha^3(2+\alpha\gamma)\bigl(\alpha+2+(1+2\alpha)\gamma+\alpha\gamma^2\bigr). $$

The constant term in $\gamma$ is the Jack pairing $2\alpha^3(\alpha+2)$.
The [coefficient table](notes/hook_family/examples.md#six-hooks-and-four-coefficients)
shows the coefficients of the other three powers of $\gamma$, which Ben Dali and
D'Adderio's conjecture requires to be nonnegative. Inverting $q$ and $t$ together
([examples](notes/hook_family/examples.md#what-the-jack-term-determines)) recovers the linear
coefficient from the Jack pairing and the three shapes.
In general these data do not determine the quadratic coefficient.
[Polynomiality and specialization](#polynomiality-for-all-triples) hold for
all triples. The library leaves general nonnegativity open.

### The canonical Stanley diagram

**Proved, up to the [five cited inputs of 8.5](#stanleys-conjecture-85).**
Let $T=(\mu,\nu;\lambda)$ have Schur coefficient $c^\lambda_{\mu\nu}=1$. The honeycomb rule
defines a Stanley diagram $D_{T}$ of weight zero from the three partitions alone, and the
[honeycomb formula](StanleyConj/HoneycombProduct.lean#L162)
(`UnionCorr.StanleySmooth.Honeycomb.honeycomb_formula`) states that

$$ \langle J_\mu J_\nu,J_\lambda\rangle_\alpha=[D_{T}]_\alpha,\qquad \langle J_\mu J_\nu,J_\lambda\rangle_{q,t}=[D_{T}]_{q,t}. $$

To evaluate the brackets, interchange L and U on the output $\lambda$
and multiply one factor per box, with arm $a$ and leg $\ell$.

| Hook choice in the product | Jack | Macdonald |
| --- | --- | --- |
| L | $a\alpha+\ell+1$ | $1-q^a t^{\ell+1}$ |
| U | $(a+1)\alpha+\ell$ | $1-q^{a+1}t^\ell$ |

The rule is named after the honeycombs of Knutson and Tao (*The honeycomb model of
$`GL_n(ℂ)`$ tensor products I*,
[arXiv:math/9807160v4](https://arxiv.org/pdf/math/9807160v4#page=34)). A honeycomb is a
configuration of line segments and rays in the plane, and up to sign the positions of its
rays are the parts of $\mu$, $\nu$ and $\lambda$. The coefficient $c_{T}$ is the number of
honeycombs with integer coordinates and these rays. When $c_{T}=1$ there is exactly one, the
rigid honeycomb of $T$. Writing it as a sum of smaller honeycombs cuts $T$ into smaller
triples, and the rule below is a recursion over such cuts. It uses only the partitions of
the smaller triples. The examples note
[draws a honeycomb](notes/stanley_8_5/canonical_diagram/examples.md#draw-the-dual-honeycomb)
and its cuts.

#### How to draw the canonical Stanley diagram

Fix $(a,\ell)$. Number rows from the bottom, starting at zero, and extend
each list of row lengths by zeros. Let $E_{T}(a,\ell)$ have a basis over
$ℚ$ consisting of one vector $e_{\rho,i}$ for each shape $\rho$
and row $0\le i < \lvert\lambda\rvert$ with $\rho_i-\rho_{i+\ell}\le a$.
Keep the three lists separate even when two shapes coincide.
The recursion below, which cuts $T$ into smaller triples along its boundary
([canonical diagram note](notes/stanley_8_5/canonical_diagram/canonical_diagram.md)),
defines a subspace $H_{T}(a,\ell)$ of relations among the row coordinates.

##### Recursion for the row relations

Form $T$ from the triples $\bigl((1),\varnothing;(1)\bigr)$ and
$\bigl(\varnothing,(1);(1)\bigr)$ by componentwise addition of row lengths and
simultaneous transposition. [Such a decomposition exists](StanleyConj/HoneycombCuts.lean#L60)
for every nonempty triple with Schur coefficient one. Use the same padding at every
node and set omitted coordinates to zero.

**Leaf.** At $(0,0)$ impose the single equation that the bottom coordinates
of the nonempty input and the output sum to zero. For other pairs and
for the empty triple, take $H=E$.

**Sum.** If $T=A+B$, form the intersections in the common row coordinates.

```math
H_{T}(a,\ell)=\sum_{b=0}^{a}\bigl(H_{A}(b,\ell)\cap H_{B}(a-b,\ell)\bigr).
```

**Transpose.** If $T=V^t$, let $M$ be the block diagonal matrix of the three
shapes of $T$, with rows and columns indexed as in their diagrams.
A box of arm at least $a$ and leg at least $\ell$ gives an entry $+1$
on either input and $-1$ on the output. All other entries are zero.

```math
H_{T}(a,\ell)=\lbrace u\in E_{T}(a,\ell):u^{𝖳}M v=0\text{ for all }v\in H_{V}(\ell,a)\rbrace.
```

##### Making the hook choices

Read the boxes of arm $a$ and leg $\ell$ in $\mu$, then $\nu$, then
$\lambda$, from the bottom up in each shape. A box in row $i$ of $\rho$
contributes L if the image of $e_{\rho,i}$ in $E_{T}/H_{T}$ lies outside
the span of the preceding images, and U otherwise. These images
[span the quotient](StanleyConj/HoneycombBasis.lean#L240), so the number
of lower hooks in this class is

$$ n_L(a,\ell)=\dim_{ℚ}E_{T}(a,\ell)-\dim_{ℚ}H_{T}(a,\ell). $$

Reverse the hook choices on the output to obtain $D_{T}$. The [diagram](StanleyConj/HoneycombCuts.lean#L136)
is independent of the cuts and padding. Permuting the hook choices of the product
within each arm and leg class gives [all common diagrams](StanleyConj/HoneycombCuts.lean#L158),
the weight-zero diagrams whose values are both the Jack pairing and the Macdonald coefficient.
The rule requires no further Littlewood–Richardson coefficients.

**[Example](notes/stanley_8_5/canonical_diagram/examples.md#3-two-equal-rows).**
Let $T=((2,1),(2,1);(3,3))$. Each shape has one box of arm 1 and leg 1,
in its bottom row. With $x_0,y_0,z_0$ the three bottom row coordinates,
the [recursion](notes/stanley_8_5/canonical_diagram/examples.md#compute-the-mixed-class-by-hand)
gives the two defining equations of $H_{T}(1,1)$.

$$ x_0+z_0=0,\qquad y_0+z_0=0. $$

Thus the two input vectors form a basis of the quotient and the output
vector is their sum. These three boxes contribute L, L, U to the product,
or $(\alpha+2)^2(2\alpha+1)$ in the Jack case. All three have the hook choice L
in $D_{T}$.

![The twelve arm and leg pairs above the hook choices of the product and the Stanley diagram obtained by reversing the output.](notes/stanley_8_5/canonical_diagram/figures/diagram.svg)

$$ \langle J_{(2,1)}^2,J_{(3,3)}\rangle_\alpha=12\alpha^4(\alpha+2)^2(2\alpha+1)(3\alpha+1). $$

**Proof dependencies.** The [count formula](notes/stanley_8_5/canonical_diagram/arm_leg_counts.md)
gives the number of lower hooks in each arm and leg class from the three partitions. Lean
proves without admissions that every diagram whose value is the Macdonald coefficient has these
counts ([`armLegCount_eq_of_macPair_eq_value`](StanleyConj/SmoothArmLeg.lean#L220)). Using
the five cited inputs, [`canonical_arm_leg_counts`](StanleyConj/SmoothArmLeg.lean#L268)
proves that a diagram with these counts exists, and that the weight-zero common diagrams are
exactly the diagrams with these counts. A diagram whose value is only the Jack pairing need
not have these counts. At ((2),(2);(2,2)), where $c_{T}=1$, an exact Sage computation finds a
diagram of weight −1 whose value is the Jack pairing
([Matveev–Wei](#matveevwei-and-the-weight-of-a-stanley-diagram)), and its product has one
lower hook fewer.

**Other Lean forms.** Schur coefficient one means that there is exactly one
Littlewood–Richardson tableau of shape $\lambda/\mu$ and content $\nu$.
[`honeycomb_formula_of_unique_tableau`](StanleyConj/HoneycombProduct.lean#L169) takes that
hypothesis directly.
[`UnionCorr.StanleySmooth.Honeycomb.Cuts.common_iff`](StanleyConj/HoneycombCuts.lean#L158)
shows that a weight-zero diagram gives both the Jack pairing and the Macdonald coefficient
exactly when, in every arm and leg class, its number of lower hooks equals the count
computed from any tree of boundary cuts. The
[Lean proof status](notes/stanley_8_5/canonical_diagram/canonical_diagram.md#lean-proof-status)
describes how Lean proves that the diagram does not depend on the cuts and the padding.

**Computing the counts.** The [tableau algorithm](notes/stanley_8_5/canonical_diagram/tableau_splits.md) and its
[Python implementation](scripts/stanley_tableau_hooks.py) compute the hook counts from one
filling. [`stanley_honeycomb_pair.py`](scripts/stanley_honeycomb_pair.py) computes the
diagram by the honeycomb rule. For each leg, the
[interval rule](notes/stanley_8_5/canonical_diagram/interval_rule.md#the-interval-rule) describes how the counts
vary with the densities of the rigid honeycomb, the multiplicities of its indecomposable
summands. The interval rule has a written proof and no Lean proof.

[Five worked examples](notes/stanley_8_5/canonical_diagram/examples.md) ·
[Offline explorer](notes/stanley_8_5/canonical_diagram/explorer.html) ·
[Proof and scope of the Lean formalization](notes/stanley_8_5/canonical_diagram/proof_guide.md)

### Macdonald nonnegativity for `ν = (2, 1^k)`

**Proved, up to five cited results.** For every $\mu$, $\lambda$ and $k\ge 0$, the
normalized Macdonald coefficient with input $\nu=(2,1^k)$ is a polynomial with nonnegative
integer coefficients in $\alpha$ and $\gamma$. This is Ben Dali and D'Adderio's Conjecture 3
([the conjectures](#the-conjectures)) for this family. The
[family theorem](StanleyConj/Hook21BddTarget.lean#L77)
`UnionCorr.Zeta.bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_nu_eq_2_1k_holds`
covers all outputs, and its [input exchange](StanleyConj/Hook21BddTarget.lean#L83) lets
either input be $(2,1^k)$. Mickler found the form of $G_{T}$ for this family, and
GPT Astra 6.2 found the proof of nonnegativity.

The normalization divides the Macdonald coefficient by $(1-t)^{2N}$, where $N=|\lambda|$. For integers
$a,b\ge 0$, not both zero,

$$ \frac{q^{a}t^{b}-1}{t-1}=\frac{(1+\alpha\gamma)^{a}(1+\gamma)^{b}-1}{\gamma}\in ℕ[\alpha,\gamma]. $$

It therefore suffices to write $G_{T}$ as a sum of terms, each a monomial in $q$ and $t$
with nonnegative exponents times $2N$ binomials $q^{a}t^{b}-1$ of this kind. The
[Schur count](StanleyConj/Hook21Schur.lean) separates two cases by the Schur coefficient
$c=c^\lambda_{\mu\nu}$. The [comparison by shape](notes/hook_family/examples.md#one-case-split-two-proofs)
places each case alongside its Jack proof.

**Schur coefficient zero or one.** If $c=0$ the Macdonald coefficient vanishes. If $c=1$, the Macdonald
form of [Conjecture 8.5](#stanleys-conjecture-85) gives $G_{T}=[D]_{q,t}$, a product of $2N$
Macdonald hooks ([`BddSmallMultiplicity.lean`](StanleyConj/BddSmallMultiplicity.lean)).
This case uses the five cited inputs of Conjecture 8.5.

**Schur coefficient at least two.** Then $\lambda/\mu$ is a vertical strip in $n=c+1\ge 3$
columns, and the [proof](StanleyConj/Hook21BddTarget.lean#L60) uses no admitted results.
Put $m=n-1$.

1. **Double Pieri.** Write $`e_r`$ for the elementary symmetric functions. The vertical
   Pieri rule writes $`P_{(2,1^k)}`$ as $`e_1e_{k+1}`$ minus a multiple of $`e_{k+2}`$.
   Applying the Pieri rule to each term writes $`G_{T}`$ as a product of $`2N-n^2-1`$
   Macdonald hooks and a core factor, a rational function of the hooks of the boxes that
   meet the strip, which Lean calls the window
   ([double Pieri calculation](notes/hook_family/double_pieri.md);
   [`UnionCorr.Hook21Mac.macPair_hook21_eq_window`](StanleyConj/Hook21BddResidue.lean#L281)).
2. **A lattice series.** The core factor is $`(-1)^m`$ times a product of $`n^2+1+2m`$
   binomials $`1-h_z`$ times a rational function $`H`$ ([labels](StanleyConj/Hook21BddLabels.lean)).
   Here $`z`$ runs over a set of labels and each $`h_z`$ is a monomial with nonnegative
   exponents. The [path identity](notes/hook_family/hook_family_nonnegativity.md#3-an-identity-on-a-path) writes
   $`H`$ as a sum over the lattice $`ℤ^{2m}`$ with one monomial above each lattice
   point. Its exponents are piecewise linear in the point. One of them is the largest sum
   of its entries over sets of pairwise nonadjacent vertices of a path.
3. **A fan.** These exponents are linear on the cones of a subdivision of the lattice. A
   tie-breaking rule chooses the cones so that each full-dimensional cone is spanned by
   $`m`$ labels of each sign ([balance](StanleyConj/Hook21BddBalance.lean#L102)).
4. **Each lattice point once.** A generic displacement assigns every lattice point,
   including the points on shared faces, to exactly one cone. Summing the geometric series
   on each cone writes $`H`$ as a finite sum of terms $`q^{A}t^{B}/\prod_{z\in F}(1-\chi_z)`$,
   where $`F`$ is the set of labels spanning the cone and $`\chi_z`$ is $`h_z`$ or $`h_z^{-1}`$ by
   the sign of $`z`$ ([partition](StanleyConj/Hook21BddPartition.lean#L66)). No overlap
   needs to be subtracted.
5. **Clear denominators.** Multiplying by the product of the $`1-h_z`$ cancels the
   denominator of each term and leaves $`n^2+1`$ binomials, one for each label outside
   $`F`$. Each of the $`m`$ negative labels in $`F`$ gives one sign, and together they cancel
   $`(-1)^m`$. Their monomials make all the exponents of $`q^{A}t^{B}`$ nonnegative
   ([`cone_term`](StanleyConj/Hook21BddFan.lean#L114)).
6. **Count.** Each term of $`G_{T}`$ is now a monomial with nonnegative exponents times
   $`(2N-n^2-1)+(n^2+1)=2N`$ binomials, so the normalized Macdonald coefficient lies in
   $`ℕ[\alpha,\gamma]`$ ([`ConeSum.nonneg`](StanleyConj/Hook21BddFan.lean#L177)).

**Where the cones come from.** The labels are the coordinate characters of a slice of the
matrix variety for $\nu=(2,1^k)$, and our notes proposed the cones as a fan for that
slice. The Lean proof does not use the slice. It proves the lattice identity directly from
the double Pieri formula and does not identify the cones with an initial ideal. The
independent Jack proof instead adds the top-dimensional components of a degeneration of
the matrix variety. For the K-polynomial that argument would lose the
[intersection terms](notes/hook_family/examples.md#what-changes-in-the-full-numerator),
which can change the higher powers of $\gamma$. Assigning each lattice point to one cone
before clearing denominators avoids them.

### Jack Stanley sums

Lean proves without `sorry` that at α = 1 the integral Jack pairing equals $c_{T}$ times the
products of the hook lengths of $\mu$, $\nu$ and $\lambda$
([`UnionCorr.StanleySum.jackAtOne_holds`](StanleyConj/StanleySumJackAtOne.lean)). This
proves one hypothesis of the Stanley sum theorems, the evaluation at α = 1 (`JackAtOne`).
Their other hypothesis, the degeneration hypothesis (`StanleyDegeneration`), says that the
tangent cone degenerates, through one-parameter subgroups of the torus, to a union of
coordinate subspaces of Stanley diagrams with multiplicities. The theorems also use the
union theorem for Jack polynomials (`unionJack`). Its two admitted results use the arguments
of Theorems A.2 and A.6 of the union note.

The [general structure conjecture](#the-conjectures) (*Revisited*, Conjecture 1.7) says that
every Jack pairing is the value of a Stanley sum of weight zero.
[`StanleySumCor.lean`](StanleyConj/StanleySumCor.lean) gives a Stanley-diagram expansion with
integer coefficients for every triple with $|\lambda|=|\mu|+|\nu|$. For triples containing boxes with arm and
leg lengths `(1, 0)`, `(0, 1)` and `(0, 0)`, the coefficients also satisfy `Σ_D c_D wt(D) = 0`.
Both conclusions assume the degeneration hypothesis. They also use the evaluation at
α = 1, which Lean proves, and the two admitted results behind the union theorem for Jack
polynomials: the product of stratum classes and the translated Jack fixed-point formula.

## The flow polytope of a triple

Let $T=(\mu,\nu;\lambda)$ be a triple with μ nonempty, ν ⊆ λ and |λ| = |μ| + |ν|. The
Macdonald coefficient $`G_{T}`$ is a product of binomials in q and t times a signed sum
over the lattice points of a polytope $`𝒫_{n,R,s}`$. The polytope depends only on three
numbers read off the triple, so every triple with the same three numbers uses the same
polytope. The rest of the triple enters separately. The first input μ determines the signed
weights of the lattice points, and ν and λ determine the monomials at which the sum is
evaluated and the factor in front. Lean proves this formula with no admissions, together with
a companion statement for the remaining triples. When in addition ν is nonempty and the
Littlewood–Richardson coefficient is positive, the same sum is, up to a monomial, the
K-polynomial of the union tangent cone $`\mathrm{TC}_{T}`$ in a second ambient space. Lean
proves this comparison using Claim K. The polytope is therefore a third way to compute
$`G_{T}`$, after the Macdonald difference operators and Claim K. It connects the operators with
the geometry of [the union correspondence](#the-geometry-the-union-correspondence).

```text
                     Macdonald coefficient G_T
                        ↗                  ↖
          endpoint factor                  Claim K
                    ↗                          ↖
   signed sum over the polytope ──────────▶ K-polynomial of TC_T
                             ambient theorem
```

**How the polytope was found.** It grew out of the L family, ν = (2,1^k). Mickler's
manuscript *Macdonald Littlewood–Richardson coefficients via congruences*
(`hidden_structure_2/wall_factorization.tex`, version of 5 September 2026) studies this
family with a kernel summed over the lattice points of a cone over a product of two
simplices ([below](#the-hook-flow-polytope)). On 12 December 2026 we extended this kernel to
every triple on the same cone, with capacity s at each of the n² boxes that index the
generators of the cone. On 13 December we wrote each term of the resulting sum as a sum over
the lattice points of a flow polytope with fixed margins, and then combined these polytopes
into the single polytope $`𝒫_{n,R,s}`$ described here. The construction is ours. A
literature search found no earlier source for one polytope of this kind shared by all
triples with the same three numbers. The arrays in Schlosser's explicit computation of the
q,t-Littlewood–Richardson coefficients can be read as flows on a network, but there the
parts of the partitions enter the balance conditions, so each triple has its own polytope.
This reading of Schlosser's formula is ours. The search was not exhaustive and we claim no
priority.
[Where the polytope comes from](notes/inprogress/macdonald_flow_polytope/three_computations.md#2-where-the-polytope-comes-from)
records the comparison.

**The three numbers.** A column of λ is **growing** if it is longer in λ than in ν. Let n be
the number of growing columns, $`R:=|\mu|-\mu'_1`$ the number of cells of μ outside its first
column and $`s:=\mu'_2`$ the height of the second column of μ. For the staircase triple
$`T_\star=((2,1),(2,1);(3,2,1))`$ they are n = 3 and R = s = 1.

**The network.** The flow network has n sources $`X_1,\dots,X_n`$ and n sinks
$`Z_1,\dots,Z_n`$, both indexed by the growing columns, and R intermediate vertices in a fixed
order. Its forward edges are of three kinds.

* **Boundary edges** go from each source to each intermediate vertex and from each
  intermediate vertex to each sink.
* Two **internal edges**, of types A and B, go from each intermediate vertex to each later
  one.
* s **direct edges** go from each source to each sink, one for each level 0 ≤ p < s. Each
  has capacity one. A **direct slot** is one of these edges, given by its sink i, its source
  j and its level p.

A **return edge** of capacity s goes from each sink back to each source. A circulation on
all the edges is **feasible** if it is nonnegative, balanced at every vertex and within these
capacities. The **flow polytope** $`𝒫_{n,R,s}`$ is the set of vectors on the forward edges that
extend to a feasible circulation. Write $`r_i`$ for the total that such a vector brings to sink
i and $`c_j`$ for the total that leaves source j. Lean proves that a nonnegative forward
vector, balanced at the intermediate vertices and at most one on the direct edges, lies in
$`𝒫_{n,R,s}`$ exactly when

```math
\sum_{i\in I}r_i-\sum_{j\in J}c_j\le s\,\lvert I\rvert\,(n-\lvert J\rvert)
```

for every set I of sinks and every set J of sources. For all n, R and s, Lean also proves
that $`𝒫_{n,R,s}`$ is a compact polytope with integral vertices and that each of its lattice
points extends to an integral feasible circulation. The sums below count a lattice point
once, however many circulations extend it.

**The formula.** Each lattice point F has a signed weight $`W_\mu(F)`$, a rational function of
q and t that depends on μ and on nothing else in the triple, and margins $r(F)$ and $c(F)$.
The **cleared numerator** is

```math
𝒩_s(T)=\sum_{F}W_\mu(F)\,Z^{r(F)}X^{c(F)},
```

where F runs over the lattice points of $`𝒫_{n,R,s}`$ and the variables take their values at
the **physical nodes**. The growing column with zero-based index a in λ, of height L in λ
and V in ν, has the source node $X=q^{-a}t^{L}$ and the sink node $`Z=q^{a+1}t^{-V-1}`$.
Suppose that μ is nonempty, ν ⊆ λ and |λ| = |μ| + |ν|. Lean proves

```math
G_T=E_s\,𝒩_s(T),
```

where the **endpoint factor** $`E_s`$ is a product of binomials in q and t determined by ν, λ
and s. The identity holds whatever the Littlewood–Richardson coefficient, including zero.
For the remaining triples Lean proves the companion statement that $`G_{T}`$ is the norm of
$`J_\lambda`$ when μ is empty and ν = λ, and zero otherwise. For $`T_\star`$ the polytope has
26,732 lattice points.

The weights come from the operators. Solving the vertical Pieri rule for the first column of
μ writes $`J_\mu`$, up to sign, as a combination of products $`e_{|\mu|-|\kappa|}\,g_\kappa`$,
where κ runs over the partitions with at most R cells and at most s rows and $`g_\kappa`$ is
the product of Macdonald's functions $`g_{\kappa_i}`$ (Macdonald, *Symmetric Functions and
Hall Polynomials*, 2nd ed., VI (2.8)). The rows of κ give the blocks of a word in Macdonald
difference operators. The word groups the first |κ| intermediate vertices into consecutive
blocks of sizes $`\kappa_1,\kappa_2,\dots`$. It gives a flow the product of the weights of its
edges and blocks, or zero if the flow uses a vertex or an internal edge that the word
excludes. So one network serves every word, and $`W_\mu(F)`$ combines the word weights with
the coefficients of the expansion. The proof evaluates each word by a strip shift identity
and a clearing identity, and it does not use Claim K. Lean also proves a factorization on the
walls. Suppose that the source nodes stay distinct and nonzero after multiplication by powers
of t, as the physical nodes do. Where the monomial $`t^{-p}Z_iX_j`$ of a direct slot equals 1
or q/t, the sum is a product of factors for the pairs (i, j′) and (i′, j) of a sink and a
source, times a residual sum.

**The geometry.** Put N := |λ| and k := |μ|. The
[ambient theorem](notes/inprogress/macdonald_flow_polytope/ambient_theorem.md) embeds the
cone $`\mathrm{TC}_{T}`$ in a representation $`𝒱_s`$ of dimension $`2N+k+n^2s`$, where $n^2s$
is the number of direct slots. For nonempty inputs with $`c^\lambda_{\mu\nu}>0`$ it states

```math
𝒩_s(T)=q^{a(\mu)}\,t^{k(k+1)/2}\,𝒦_{𝒱_s}(\mathrm{TC}_T)(q,t^{-1}),
```

where a(μ) is the sum of the arm lengths of the cells of μ and $`𝒦_{𝒱_s}`$ is the K-polynomial
of the cone in $`𝒱_s`$. Lean proves the ambient theorem. For the same triples it constructs
one graded presentation of $`\mathrm{TC}_{T}`$ in $`𝒱_s`$ in which this identity, Claim K and
$`G_{T}=E_s\,𝒩_s(T)`$ hold together. Both results use Claim K, so they are proved up to the
two cited theorems of Haiman.
[Three ways to compute a Macdonald coefficient](notes/inprogress/macdonald_flow_polytope/three_computations.md)
follows the staircase triple through all three computations, where the cone is the cone
over Gr(3,6).

**Resolutions.** The polytope also suggests a resolution of the cone. A **fibre** is the set
of lattice points with given occupied direct slots and given total margins. The **flow
resolution conjecture** says that for nonempty inputs with $`c^\lambda_{\mu\nu}>0`$, the
coordinate ring of $`\mathrm{TC}_{T}`$ has a finite equivariant free resolution over the
polynomial ring of $`𝒱_s`$ whose generators are assigned to fibres in the following way. For
each fibre, the sum of $`W_\mu(F)\,Z^{r(F)}X^{c(F)}`$ over its lattice points is the
alternating character of the generators assigned to it, times the monomial in the ambient
theorem. The conjecture is stated in Lean. Lean derives it from the ambient theorem and two
explicit hypotheses. The first is the graded form of Hilbert's syzygy theorem. The second
compares the fibre sums with a formula indexed by sets of direct slots.
[Stabilization](notes/inprogress/macdonald_flow_polytope/stabilization.md) gives written
arguments for both. Stabilization allows identity pairs: direct summands of two free
generators of equal shift in adjacent degrees, with the identity as differential. Written
proofs with exact checks give resolutions for every triple with $`c_{T}>0`$ and first
input $`(2,1^m)`$ ([the hook resolution](notes/inprogress/macdonald_flow_polytope/hook_resolution.md)) and for
the staircase triple
([the one-vertex resolution](notes/inprogress/macdonald_flow_polytope/one_vertex_resolution.md#6-lifting-to-the-three-corner-tangent-cone)).
Constructing the differentials directly from operations on flows is open in general.

The weights $`W_\mu(F)`$ are signed, so the formula does not by itself prove the positivity in
[Conjecture 3 of Ben Dali and D'Adderio](#the-conjectures).
[Flow polytopes and positivity](notes/inprogress/macdonald_flow_polytope/flow_polytopes_and_positivity.md)
compares it with results on flow polytopes, chessboard complexes and Segre syzygies, and asks
which of them could give that positivity.

**Facets and codegree.** Call a pair (I, J) of a set of sinks and a set of sources
admissible if |I| = 1 and J = ∅, or I is the set of all sinks and |J| = n − 1, or I and J
are both nonempty and proper. For n ≥ 2 and R, s ≥ 1, Lean proves that among the vectors
balanced at the intermediate vertices, $`𝒫_{n,R,s}`$ is cut out by the nonnegativity
inequalities, the capacity inequalities of the direct edges and the cut inequalities of the
admissible pairs. Each of these inequalities is an equality at a point of the polytope where
all the others are strict, none of them can be omitted, and there are

```math
2nR+R(R-1)+2n^2s+(2^n-2)^2+2n
```

of them. The facets of $`𝒫_{n,R,s}`$, its exposed faces of codimension one, are exactly the
faces on which one of these inequalities is an equality, so this is the number of facets.
For n, R, s ≥ 1, Lean also proves that the polytope has dimension
$`2nR+R(R-1)+n^2s-R`$, that its relative interior consists of the balanced vectors
satisfying every inequality strictly, and that for k ≥ 1 the relative interior of the dilate
$`k\,𝒫_{n,R,s}`$ contains an integer point exactly when k ≥ 2 and m + 1 ≤ (k − 1)sn, where
$`m:=R+\lceil\lfloor R^2/2\rfloor/n\rceil`$. So the codegree, the least such k, is
$`1+\lceil(m+1)/(sn)\rceil`$. The facet and codegree theorems and their proofs are ours,
found on 18 December 2026 from exact computations of the facets and codegrees.
[Facets and codegree](notes/flow_polytope/facets_and_codegree.md) gives the arguments and
the checks.

**The hook case.** For μ = (2,1^k), R = s = 1, so the polytope has one intermediate vertex
and one level of direct edges. The flows through the vertex form Mickler's cone, and
[the hook flow polytope](#the-hook-flow-polytope) studies this case through the
triangulations of the cone.

The first nine results below have no admissions. For the formula for every triple, CI checks
the absence of admissions through [`scripts/Highlights.lean`](scripts/Highlights.lean). The next two use Claim K
and through it two cited theorems of Haiman. The flow resolution conjecture is stated, and Lean derives it from
the two explicit hypotheses above. The
[Lean note](notes/inprogress/macdonald_flow_polytope/lean_formalization.md) gives the steps of
the proofs.

| Result | Lean |
| --- | --- |
| The flow polytope of a triple is compact and integral | [`MacdonaldFlow.triplePolytope_integral`](StanleyConj/MacdonaldFlowPolytope.lean) |
| Description by cut inequalities | [`MacdonaldFlow.mem_polytope_iff_cuts`](StanleyConj/MacdonaldFlowCuts.lean) |
| Irredundant description by inequalities, and their number | [`MacdonaldFlow.exists_facet_witness`](StanleyConj/MacdonaldFlowFacets.lean), [`MacdonaldFlow.card_facetIneq`](StanleyConj/MacdonaldFlowFacets.lean) |
| The facets and their number | [`MacdonaldFlow.isFacet_polytope_iff`](StanleyConj/MacdonaldFlowRelativeInterior.lean), [`MacdonaldFlow.ncard_facets`](StanleyConj/MacdonaldFlowRelativeInterior.lean) |
| Dimension and relative interior | [`MacdonaldFlow.polytopeDim_polytope`](StanleyConj/MacdonaldFlowRelativeInterior.lean), [`MacdonaldFlow.intrinsicInterior_polytope`](StanleyConj/MacdonaldFlowRelativeInterior.lean) |
| The codegree | [`MacdonaldFlow.isLeast_codegree_intrinsicInterior`](StanleyConj/MacdonaldFlowRelativeInterior.lean) |
| The Macdonald coefficient as endpoint factor times the signed sum | [`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum`](StanleyConj/MacdonaldFlowLatticeFormula.lean) |
| The formula for every triple | [`MacdonaldFlow.macPair_eq_flowPairing`](StanleyConj/MacdonaldFlowLatticeFormula.lean) |
| Factorization on the walls | [`MacdonaldFlow.Wall.latticeSum_factorization`](StanleyConj/MacdonaldFlowLatticeWalls.lean) |
| Ambient theorem, with Claim K | [`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`](StanleyConj/MacdonaldFlowAmbient.lean) |
| The three identities in one presentation, with Claim K | [`MacdonaldFlow.Cone.threeEqualities_exists`](StanleyConj/MacdonaldFlowAmbient.lean) |
| Flow resolution conjecture | [`MacdonaldFlow.Cone.FlowResolutionConjecture`](StanleyConj/MacdonaldFlowCone.lean) |
| Flow resolution conjecture from two hypotheses | [`MacdonaldFlow.Cone.flowResolutionConjecture_of_freeDiagrams`](StanleyConj/MacdonaldFlowDiagramCriterion.lean) |

## Other results proved along the way

Conjectures from our papers and related work:

* *Revisited*, Conjecture 1.5, the diagram form of Conjecture 8.5, and the Macdonald forms
  of Conjecture 8.5 in our unpublished notes. These follow from the theorem above and use
  its five admitted results ([Conjecture 8.5](#stanleys-conjecture-85)).
* *Hidden Structure*, Observation 1.9: the 26-term sum gives the pairing at $`T_\star`$
  (`MacStanleySums.C2.jackPair_eq_petersenJackValue`, no admitted results;
  [the sum](#micklers-26-term-petersen-sum)).
* *Hidden Structure*, Lemma 5.12, in geometric form: the class of the cone over Gr(3,6) is
  invariant under $`S_6\times ℤ_2`$ (`UnionCorr.WeylInv.classPWeylInvariance`, no
  admitted results; [three-column symmetry](#three-column-symmetry)).
* *Hidden Structure*: the congruences between coefficients of pivot-related triples,
  proved in *Congruences*. Lean proves the Macdonald congruences of *Congruences*,
  Theorem 2, with no admitted results, and deduces them for the ordinary Macdonald coefficients
  (`MacCongruence.macPair_pivot`;
  [the congruences](#macdonald-laurent-and-pivot-congruences)).
* Alexandersson and Féray, *A positivity conjecture on the structure constants of shifted
  Jack functions*, [arXiv:1912.05203v1, Proposition 2](https://arxiv.org/pdf/1912.05203v1#page=4),
  strengthened from rational to integer coefficients
  (`ShiftedJack.alexandersson_feray_1912_05203v1_prop_2_integer_strengthening`, one
  admitted result; [shifted Jack products](#shifted-jack-products)). Their positivity conjecture
  remains open.

Published theorems formalized with no admitted results:

* Mickler, *Congruences*, Theorems 2 and 3, with Propositions 5–7 and Lemma 8
  ([congruences](#macdonald-laurent-and-pivot-congruences)).
* Alexandersson and Mickler, Theorems 1.6 and 1.7, the explicit diagrams for rectangular
  outputs and for unions with a rectangle, and Cai and Jing, Theorem 4.7
  ([rectangular output](#jack-pairings-with-rectangular-output),
  [union with a rectangle](#union-with-a-rectangle)).
* Knop and Sahi, Theorems 1.1 and 5.1, and Lapointe and Vinet, Theorem 2
  ([polynomiality](#polynomiality-for-all-triples)).
* Existence and uniqueness of the Jack and Macdonald polynomials, their Pieri rules and
  norm formulas, and Matveev and Wei, Theorem 1.4
  ([Jack and Macdonald polynomials](#jack-and-macdonald-polynomials),
  [Matveev–Wei](#matveevwei-and-the-weight-of-a-stanley-diagram)).

## Macdonald Laurent and pivot congruences

Lean proves the results in this section without `sorry`.

**Background: Laurentness.** Let $d^\lambda_{\mu\nu}(q,t)$ be the coefficient of
$`J^\#_\lambda`$ in $`J^\#_\mu J^\#_\nu`$, where $`J^\#_\rho`$ is the shifted integral
Macdonald function of *Congruences*, §3. It is an inhomogeneous function of degree $|\rho|$
that vanishes at the points $q^\kappa$ of all other partitions $\kappa$ with
$|\kappa|\le|\rho|$, and its part of top degree is $J_\rho$, with the $i$-th variable scaled
by $t^{1-i}$. Let $j_\lambda$ be the squared norm of $J_\lambda$. The norm-cleared
coefficients $`G^\#_{\mu\nu;\lambda}:=j_\lambda\,d^\lambda_{\mu\nu}(q,t)`$, written
$g^\lambda_{\mu\nu}$ in *Congruences*, lie in $`R=ℚ[q^{\pm1},t^{\pm1}]`$.

Lean proves this in
[`MacCongruence.mickler_2606_17822v3_thm_2_mac_lr_laurent`](StanleyConj/MacCongruenceMain.lean#L102).

**Mickler's pivot congruences** (R. Mickler, *Congruences of shifted Jack
Littlewood–Richardson coefficients*, [arXiv:2606.17822v3](https://arxiv.org/abs/2606.17822v3),
Theorem 2).
Write $n(\sigma)=\sum_{i\ge 1}(i-1)\sigma_i$ and $n(\mu,\nu,\lambda)=n(\mu)+n(\nu)+n(\lambda)$.
A pivot moves one box of one of the three partitions, $\sigma$, from row $a$ to a row $b$
with $a < b$, producing $\tilde\sigma$. The pivot hook is
$h_\sigma=1-q^{\sigma_a-\sigma_b-1}t^{b-a}$. With the other two partitions fixed, the three
congruences in $R$ are the following.

```math
\begin{aligned} t^{-n(\mu,\nu,\lambda)}G^\#_{\mu\nu;\lambda} &\equiv t^{-n(\mu,\nu,\tilde\lambda)}G^\#_{\mu\nu;\tilde\lambda} &&\pmod{h_\lambda},\\ t^{-n(\mu,\nu,\lambda)}G^\#_{\mu\nu;\lambda} &\equiv t^{-n(\tilde\mu,\nu,\lambda)}G^\#_{\tilde\mu\nu;\lambda} &&\pmod{h_\mu},\\ t^{-n(\mu,\nu,\lambda)}G^\#_{\mu\nu;\lambda} &\equiv t^{-n(\mu,\tilde\nu,\lambda)}G^\#_{\mu\tilde\nu;\lambda} &&\pmod{h_\nu}. \end{aligned}
```

The three congruences are
[`mickler_2606_17822v3_thm_2_pivot_congruence_lambda`](StanleyConj/MacCongruenceMain.lean#L177),
[`mickler_2606_17822v3_thm_2_pivot_congruence_mu`](StanleyConj/MacCongruenceMain.lean#L202) and
[`mickler_2606_17822v3_thm_2_pivot_congruence_nu`](StanleyConj/MacCongruenceMain.lean#L189),
in the namespace `MacCongruence`.

Lean also proves Theorem 3 of *Congruences*. For coefficients $a_\rho\in ℚ(q,t)$, the sum
$`\sum_\rho a_\rho J_\rho`$ has coefficients in $`ℚ[q^{\pm1},t^{\pm1}]`$ exactly when the
shifted sum $`\sum_\rho a_\rho J^\#_\rho`$ does
([`MacCongruence.mickler_2606_17822v3_thm_3_laurent_shift_iff`](StanleyConj/MacShiftLaurentMain.lean#L204)).

The supporting results are the output and input congruences (Propositions 5 and 7), the skew
Laurent property (Proposition 6), and the dual-Laurent skew-sum lemma (Lemma 8); see
[`MacCongruenceMain.lean`](StanleyConj/MacCongruenceMain.lean) and
[`MacSkewDualityMain.lean`](StanleyConj/MacSkewDualityMain.lean).

### A pivot at the Petersen triple

Keep $\mu=\nu=(2,1)$ and move the last box of the bottom row of $(3,2,1)$
to a new fourth row. The outlined bottom-left box stays in place. Its arm decreases by
one and its leg increases by one, so its old lower hook equals its new upper
hook.

![The amber box moves to the top. At the outlined bottom-left box, arm and leg change from (2,2) to (1,3).](docs/pivot.svg)

Write $G_\lambda$ and $g_\lambda$ for the Macdonald coefficient and the integral Jack pairing
with these fixed inputs. We abbreviate $(3,2,1)$ to `321` and $(2,2,1,1)$ to
`2211`. The output statistics $n(\lambda)$ are 4 and 7. In [Mickler, *Congruences
of shifted Jack Littlewood–Richardson coefficients*, v3, §3.4, Example 5](https://arxiv.org/html/2606.17822v3#S3.SS4),
cancelling the common input powers of $t$ gives

$$ t^{-4}G_{321}\equiv t^{-7}G_{2211}\pmod{1-q^2t^3}. $$

Lean derives the [congruence of the ordinary Macdonald coefficients](StanleyConj/UnionMacWalls.lean#L108)
from the shifted theorem for triples with $|\mu|+|\nu|=|\lambda|$. For Jack,
[Mickler, *Hidden Structure*,
v1, equations (2)–(3)](https://arxiv.org/pdf/2605.10608v1#page=1) gives

$$ g_{321}-g_{2211}=2\alpha^4(1+2\alpha)(3+2\alpha)(\alpha^2+6\alpha-4). $$

At $\alpha=-3/2$ the common Jack hook $2\alpha+3$ vanishes, and both values are $1215/4$.
The move changes the Schur coefficient from two to one. The
[diagram for `2211`, equation (106)](https://arxiv.org/pdf/2605.10608v1#page=36)
has the hook choice U on every box, so the pairing uses six upper input hooks and
six lower output hooks.

## Mickler's 26-term Petersen sum

Lean verifies Mickler's formula for the triple `((2, 1), (2, 1); (3, 2, 1))`, which has Schur
coefficient 2. The formula is given in
[*The Stanley conjecture revisited*, arXiv:2401.01582v3, Eq. (48)](https://arxiv.org/pdf/2401.01582v3#page=20).
Lean uses the equivalent form in [*Hidden Structure of Jack Littlewood–Richardson Coefficients*,
arXiv:2605.10608v1, Observation 1.9, Eq. (15)](https://arxiv.org/pdf/2605.10608v1#page=4):

```math
\left\langle J_{(2,1)}J_{(2,1)}, J_{(3,2,1)}\right\rangle_\alpha = 7[D_{\varnothing}]_\alpha - 2\sum_{b\in B}[D_{\{b\}}]_\alpha + \sum_{\{b,c\}\in E(\Theta)}[D_{\{b,c\}}]_\alpha.
```

The ten flip labels form the vertex set $B$ of the Petersen graph $\Theta$.
For $F\subseteq B$, apply the flips in $F$ to the
[reference diagram](StanleyConj/S6DirectStanleySum.lean) to obtain $D_{F}$.
Its Jack hook product $[D_{F}]_\alpha$ uses the displayed hook choices on the
inputs and the opposite ones on the output. The
[fifteen edges](StanleyConj/S6StanleySumsData.lean#L384) select the double flips.

![The Petersen graph and the reference diagram with b₃, c₁ and c₆ outlined](docs/petersen.svg)

Mickler groups three cells into one vertex in [*Hidden Structure*, v1, equations
(12)–(16), pp. 4–5](https://arxiv.org/pdf/2605.10608v1#page=4).
For instance, flipping $\tilde b_3$ changes `b₃` and `c₁` from U to L and `c₆`
from L to U. That term has multiplier $-2$. The edge from $\tilde b_3$ to
$c_2$ flips those same three cells and `c₂`, with multiplier $+1$.
Thus the graph specifies $1+10+15=26$ diagrams. The multipliers sum to
$7-20+15=2$, the Schur coefficient. The Jack sum gives the polynomial
in [Mickler, *The Stanley conjecture revisited*, v3, Example 1.2](https://arxiv.org/pdf/2401.01582v3#page=2).

$$ g_{21,21;321} = 6\alpha^4(2+\alpha)(1+2\alpha)(2+11\alpha+2\alpha^2). $$

| Result at the Petersen triple | Lean declaration | Status |
|---|---|---|
| The 26 terms evaluate to the integral Jack pairing. | [`jackPair_eq_petersenJackValue`](StanleyConj/S6DirectStanleySum.lean) | Proved by double Pieri and an exact polynomial identity. |
| The same sum, with the hook choices on the output read as hooks in the denominator, gives the coefficient of `J_λ` in `J_μ J_ν`. | [`micklerWindow_zero`](StanleyConj/S6MicklerWindows.lean) | Proved at zero parameters in both window families, with division by the Jack norm of `λ`. |
| The same 26 diagrams give a Macdonald Stanley sum with Laurent coefficients and the diagram-weight factor. | [`phiPetersen_represents`](StanleyConj/S6DirectStanleySum.lean) | Proved by double Pieri and an exact polynomial identity after `t = s² q`. |

The declarations are in the namespace `MacStanleySums.C2`. These evaluations use no `sorry`
and do not use the chamber identifications of
[Stanley sums of chambers](#stanley-sums-of-chambers). A second Stanley sum, with 27 terms,
also gives the Jack pairing and the Macdonald coefficient at the same triple
(`jackPair_eq_directJackValue` and `c2PaperSum_holds`). Mickler's seven-parameter identity
([*Hidden Structure*, Conjecture 1.7, Eq. (11)](https://arxiv.org/pdf/2605.10608v1#page=4))
remains open in Lean for arbitrary parameters.

### A window with 13 output boxes

Mickler's *Macdonald Littlewood–Richardson coefficients via congruences*
(`wall_factorization_2.tex`, 7 December 2026, Example 2.20 and Figure 1,
pp. 8–9) gives a larger triple with the same Schur coefficient two.

$$ T_{13} := \bigl((3,2,2,1),(2,1,1,1);(4,3,3,1,1,1)\bigr). $$

The manuscript calls this triple $E_3$.

![The twelve white cells of the 13-box example match the staircase cells. The fourteen exterior cells have the hook choice U or L.](docs/staircase-window.svg)

Read rows from the bottom and columns from the left, starting at one. Delete
row 4 and column 2 of the first input and output. Factoring off the extra
row of the middle strip component and removing a common row of the second
input and output leaves the staircase triple $T_\star$. The cell names identify the
twelve cells in the original diagrams that correspond to the boxes of $T_\star$.

The fourteen coloured cells give the exterior factor. For example, the
second box in the bottom row of the output has arm and leg both equal
to two. Its hook choice is L, so in the Macdonald coefficient it contributes the
upper hook $1-q^3t^2$, with Jack limit $3\alpha+2$ after
division by $1-t$.

For the Jack window formula, apply the 26 flip sets to the white cells.
Compute each hook **in the larger partition**. For instance, the upper
hook at `c₄` is $4\alpha+5$ in the output, compared with $3\alpha+2$ in
the staircase. Multiply each core product by the same fourteen exterior
hooks, reversing the hook choices on the output throughout, and sum with the Petersen
multipliers to obtain the predicted integral pairing.

**Exact computation.** In [`S6MicklerWindows.lean`](StanleyConj/S6MicklerWindows.lean)
this is the [family with extra rows](#the-seven-parameter-window-families) with
`(m₁,m₂,m₃,n₁,n₂,r₁,r₂) = (1,0,1,1,0,1,0)`.
The [Sage check](checks/stanley_examples.py) reads the diagrams and hook choices
from Lean. For this tuple and the all-zero tuple the predicted pairing
agrees with both double Pieri and an independent calculation using Jack
orthogonality. The check uses exact polynomial identities in $\alpha$.
Of these two cases, the all-zero case also has a Lean proof here.

Run `lake build StanleyConj.S6MicklerWindows` followed by
`sage -python -B checks/stanley_examples.py` from the repository root.
This also checks the five Schur coefficients, the six-hook specialization,
the pivot and the [rectangular window](#a-two-column-window).

### The seven-parameter window families

*Hidden Structure* states its seven-parameter identity for the union of two families of
windows of $T_\star$ ([v1, Eq. (25), p. 8](https://arxiv.org/pdf/2605.10608v1#page=8)).
The figure draws them as in the paper. On the left is the family with the extra row block
$r_2$, and on the right the family with the extra column block $n_4$.

![The two seven-parameter window families of the Petersen triple, each drawn as the two inputs over the output in French notation](docs/window-families.svg)

A row labelled by a parameter stands for that many rows, and a column labelled by a
parameter for that many columns. The sand cells are the twelve boxes of $T_\star$, named as
in [the 26-term sum](#micklers-26-term-petersen-sum). The blue and green cells are the
exterior cells, with hook choices U and L. Their hooks give the exterior factor $F_W$, with
the hooks of the output in the denominator. The grey cells have no factor. With every
parameter equal to zero both families give $T_\star$, and the
[window with 13 output boxes](#a-window-with-13-output-boxes) belongs to the first family.

For arbitrary nonnegative parameters, set `w = n₁ + n₂ + 2` and `d = n₁ + 2`.
In the table, `x^h` means `h` rows of width `x`, listed from bottom to top as drawn.

| Partition | Extra rows, row blocks from the bottom | Extra columns, row blocks from the bottom |
|---|---|---|
| `μ` | `w^(r₂+1), d^m₂, (d−1)^(r₁+1), 1^m₁` | `w, d^m₂, (d−1)^(r₁+1), 1^m₁` |
| `ν` | `2, 1^(r₂+r₁+1+m₃)` | `2+n₄, 1^(r₁+1+m₃)` |
| `λ` | `(w+1)^(r₂+1), d^(m₂+r₁+1), 1^(m₁+m₃+1)` | `w+n₄+1, d^(m₂+r₁+1), 1^(m₁+m₃+1)` |

[`MicklerPetersenWindowConjecture`](StanleyConj/S6MicklerWindows.lean) states the identity
for both families, and [`windowShape` and `windowMarks`](StanleyConj/S6MicklerWindows.lean)
give the shapes and the marked cells. Run `python3 scripts/render_window_family.py` from the
repository root to draw the figure. The script first checks, for every choice of the
parameters in {0, 1, 2}, that the drawn diagrams expand to the partitions in the table.

## Jack pairings with rectangular output

**Proved.** Let $\lambda = (r^s)$ have width $r$ and height $s$. The integral pairing
of the product $`J_\mu\,J_\nu`$ with $J_\lambda$ is nonzero exactly when $\nu$ fits inside $\lambda$ and
$\mu$ is the diagram obtained by rotating the remaining cells through 180°.
For these inputs the pairing factors into four hook products.

```math
g_{\mu\nu;\lambda} := \langle J_\mu\,J_\nu, J_\lambda\rangle = c_\mu(\alpha)\,c'_\nu(\alpha)\,h_1^\lambda(\mu)\,h_2^\lambda(\nu)
```

Here $c_\mu$ and $c'_\nu$ are the lower and upper hook products. With rows and
columns numbered from zero, the factor of $h_1^\lambda(\mu)$ at cell $(i,j)$ is
the leg in $\mu$ plus $`\left(r-j\right)\,\alpha`$. The factor of $h_2^\lambda(\nu)$ is $`s-i+j\,\alpha`$.

W. Cai and N. Jing, *Jack vertex operators and realization of Jack functions*,
[arXiv:1108.2007v2](https://arxiv.org/pdf/1108.2007v2#page=13), Theorem 4.7,
pp. 13–14, use a horizontal Pieri expansion. The Lean proof uses vertical
Pieri and induction on columns. See
[`SymFun.CaiJing.cai_jing_1108_2007v2_thm_4_7_rectangular_pairing`](StanleyConj/CaiJingRectangle.lean#L548).

**Two explicit Stanley diagrams.** P. Alexandersson and R. Mickler,
*New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=4), Theorem 1.6,
equations (5)–(6), p. 4, specify the hooks for this pairing. The
[Lean construction](StanleyConj/AlexanderssonMicklerRectangle.lean#L193)
`SymFun.AlexanderssonMickler.alexandersson_mickler_2309_13870v3_thm_1_6_rectangular_diagram`
proves that both assignments have weight zero and give the same integral pairing.

| Diagram | Hook choice on $\mu$ | Hook choice on $\nu$ | Output cells $(i,j)$ with hook choice L |
|---|---|---|---|
| `rectangularDiagram` | L | U | Those with $(s-1-i,j)\in\mu$ |
| `swappedRectangularDiagram` | U | L | Those with $(s-1-i,j)\in\nu$ |

Every other output cell has the hook choice U. The pairing uses the opposite hook at
each output cell. Dividing by the squared norm $j_\lambda$ leaves the recorded
output hooks in the denominator. Write $\Delta_\rho$ for their product in the diagram
whose hook choices on the output are determined by $\rho$. Lean proves both expressions from
[Corollary 2.8 and equation (21), pp. 14–15](https://arxiv.org/pdf/2309.13870v3#page=14).

```math
g^\lambda_{\mu\nu} = \frac{g_{\mu\nu;\lambda}}{j_\lambda} = \frac{c_\mu(\alpha)\,c'_\nu(\alpha)}{\Delta_\mu} = \frac{c'_\mu(\alpha)\,c_\nu(\alpha)}{\Delta_\nu}
```

## Union with a rectangle

**Proved.** Let $R = (r^s)$ and let $\mu$ be any partition. Put
$\lambda := \mu \cup R$ and $\sigma := \mu \cap R$. Write $\bar\sigma$ for
the rotation of $R\setminus\sigma$ through 180°. Lean proves that the
integral pairing with output $\lambda$ is nonzero exactly when the second
input is $\bar\sigma$.

The [rectangular union proof](StanleyConj/AlexanderssonMicklerUnion.lean#L237)
`SymFun.AlexanderssonMickler.alexandersson_mickler_2309_13870v3_cor_3_6_rectangular_union`
uses P. Alexandersson and R. Mickler, *New cases of the Strong Stanley
Conjecture*, [arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=22),
Corollary 3.6 and Figure 26, pp. 22–23. Let $K$ be the smallest rectangle
containing the skew shape $\lambda/\mu$. Translate $K$ and $\mu\cap K$ to the origin to
obtain $(k^\ell)$ and $\mu_2$. The Jack coefficient satisfies

```math
g^{\lambda}_{\mu\bar\sigma} = F\,g^{(k^\ell)}_{\mu_2\bar\sigma}
```

The factor $F$ uses lower hooks to the left of $K$ and upper hooks below
it, with the hooks of $\mu$ in the numerator and those of $\lambda$ in the
denominator. All other exterior hooks cancel. If $R$ is already contained in
$\mu$, then $K$ is empty and $F=1$.

Following R. Mickler, *The Stanley conjecture revisited*,
[arXiv:2401.01582v3](https://arxiv.org/pdf/2401.01582v3#page=11), Corollary 2.11,
p. 11, we first apply [windowing](StanleyConj/JackWindow.lean), which Lean proves in this
case by vertical Pieri induction on the common initial rows and columns. We then apply
Cai–Jing inside $K$. [Extending the two diagrams](StanleyConj/JackWindowDiagram.lean)
gives two explicit weight-zero assignments for the same integral pairing,
proving [Alexandersson–Mickler Theorem 1.7, p. 4](https://arxiv.org/pdf/2309.13870v3#page=4)
in [`alexandersson_mickler_2309_13870v3_thm_1_7_rectangular_union`](StanleyConj/AlexanderssonMicklerUnion.lean#L316).

### A two-column window

Take $\mu=(4,2,2,1,1)$ and $R=(3^4)$. The union $\lambda=(4,3,3,3,1)$
adds the four cells marked +. Rotating them by 180° gives $\nu=(2,1,1)$.
This is [Mickler, *The Stanley conjecture revisited*, v3, Example 1.16,
p. 7](https://arxiv.org/pdf/2401.01582v3#page=7).

![The outlined two-by-three rectangle contains two cells of μ and the four added cells. The dotted cells cancel.](docs/rectangular-union.svg)

The smallest rectangle $K$ has two columns and three rows. Translating its
intersection with $\mu$ to the origin gives $\mu_2=(1,1)$. In the exterior
ratio $F$, take the three L hooks on the left and the two U hooks below
from each diagram. The dotted cells have identical hooks and cancel.
The first fraction comes from the three hooks to the left of the window.
The second comes from the two hooks below it.

```math
F = \frac{2(\alpha+4)(\alpha+3)}{(2\alpha+4)(2\alpha+3)(2\alpha+2)}\,\frac{2\alpha(3\alpha+2)}{(3\alpha+3)(2\alpha+3)}.
```

The resulting identity is for the **coefficient** in the integral Jack basis.

```math
g^{(4,3,3,3,1)}_{(4,2,2,1,1),(2,1,1)} = F\,g^{(2,2,2)}_{(1,1),(2,1,1)}.
```

## Polynomiality for all triples

**Proved.** For every triple, the integral Jack pairing lies in `ℤ[α]` and the
Macdonald coefficient lies in `ℤ[q,t]`. The normalized Macdonald coefficient of Ben Dali and D'Adderio is a
polynomial over `ℚ` in `α = (1 − q)/(1 − t)` and `γ = t − 1`, and its constant term in `γ`
is the integral Jack pairing.

| Result | Lean declaration |
| --- | --- |
| Integral Jack pairing in `ℤ[α]` | [`SymFun.jackPair_integral`](StanleyConj/JackIntegrality.lean#L147) |
| Macdonald coefficient in `ℤ[q,t]` | [`SymFun.macPair_integral`](StanleyConj/MacPairIntegral.lean#L256) |
| Normalized Macdonald coefficient in `ℚ[α,γ]`, with the Jack pairing at `γ = 0` | [`SymFun.bddPair_polynomial_with_jack_specialization`](StanleyConj/BddPairPolynomial.lean#L166) |

For arbitrary partitions `μ, ν, λ`, Lean proves that the Macdonald coefficient
`G(q,t) = ⟨J_μ J_ν, J_λ⟩` belongs to `ℚ[q,t]`. The product `J_μ J_ν` has coefficients in
`ℚ[q^±1, t^±1]`, and `J_λ` lies in the dual of that lattice for the scalar product, so the
coefficient lies in `ℚ[q^±1, t^±1]`. The coefficient has no pole at `q = t = 0`, which rules out
negative powers of either variable.
See [`macPair_is_polynomial`](StanleyConj/MacPairPolynomial.lean).

With `q = 1 + αγ`, `t = 1 + γ` and `N = |λ| = |μ| + |ν|`, the normalized Macdonald coefficient is
`G(1 + αγ, 1 + γ) / γ^(2N)`. The Jack limit gives vanishing of every coefficient below
degree `2N` in `γ`. Division thus takes place in `ℚ[α,γ]`, and the constant coefficient
in `γ` is the integral Jack pairing in `ℚ[α]`. The Jack pairing, the Macdonald coefficient and
its normalized form all vanish when `|μ| + |ν| ≠ |λ|`. The joint theorem is
[`bddPair_polynomial_with_jack_specialization`](StanleyConj/BddPairPolynomial.lean).

Lean also proves `G(q,t) ∈ ℤ[q,t]`. The hook factors and their reciprocals have
integer numerators and denominators with denominator constant term one. Removing
the last column and using vertical Pieri in both factors gives the same property
for the coefficient. A rational polynomial with such a denominator has integer
coefficients by induction on total degree. Extracting the coefficient of
`γ^(2N)` gives `jackPair_integral` for every triple. Applying the same argument
to ordinary monomial coefficients gives Lapointe–Vinet's Theorem 2. Both Lean
proofs are independent of the tableau formula. See
[MacPairIntegral.lean](StanleyConj/MacPairIntegral.lean) and
[JackIntegrality.lean](StanleyConj/JackIntegrality.lean).

The integer-coefficient statements also have a classical derivation. Macdonald expands
`J_λ[X/(1-t)]` in Schur functions, and Sahi proves its coefficients lie in `ℤ[q,t]`.
The Hall pairing of this function with `(J_μ J_ν)[X(1-q)]` is exactly `G(q,t)` and
has integer coefficients. Macdonald gives the implication from Kostka integrality
to the Macdonald coefficient in VI §8, Example 11(b), and passes to the Jack limit in
VI §10, Example 2(d). Substitution and division by `γ^(2N)` also preserve integrality
in the Ben Dali–D'Adderio variables.
[Macdonald, VI §8, Example 11(b)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=378),
[VI §10, Example 2(d)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=395),
[Sahi, Theorem 1.2](https://ow3.math.rutgers.edu/~sahi/Reprints/96imrn-interpolation.pdf#page=2).

For the Jack pairing, Macdonald also gave a direct deduction in 1995. Write `m_μ` for the
monomial symmetric function and `u_μ` for the product of the factorials of the
multiplicities of the parts of `μ`. The augmented monomials `u_μ m_μ` form a `ℤ`-basis of
`ℤ[p₁,p₂,…]`, and the Jack scalar product on power sums has diagonal entries `z_ρ α^ℓ(ρ)`.
Thus integrality of the augmented-monomial coefficients of each `J_λ` implies
`⟨J_μ J_ν, J_λ⟩_α ∈ ℤ[α]` for every triple. Lapointe–Vinet proved integrality for ordinary
monomial coefficients in 1995. Knop–Sahi proved Macdonald's augmented-monomial conjecture in
their 1996 preprint, Theorem 1.1.
[Macdonald, VI (10.26), (10.33)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=393),
[Lapointe–Vinet, Theorem 2](https://arxiv.org/pdf/q-alg/9509002#page=6),
[Knop–Sahi, Theorem 1.1](https://arxiv.org/pdf/q-alg/9610016#page=2).

The Lean proof of Macdonald's lattice inclusion writes `u_μ m_μ` as a sum over
ordered tuples of distinct variables. Multiplication by a power sum adds one variable,
and subtracting the terms with repeated indices gives an integral recurrence. The
lattice inclusion and the resulting implication in Remark (10.33) have no `sorry`
dependencies. See [AugmentedMonomial.lean](StanleyConj/AugmentedMonomial.lean).

Lean proves both parts of [Knop–Sahi, Theorem 5.1](https://arxiv.org/pdf/q-alg/9610016#page=13)
for every composition. The theorem writes Jack polynomials as weighted sums over fillings of
the diagram of the composition. The sum over 0-admissible fillings gives the nonsymmetric
polynomial `F`. The sum over admissible fillings gives the integral Jack polynomial `J` indexed
by the decreasing rearrangement of the same rows. Both sums use the twisted hooks
of the original diagram. The terms admissible, 0-admissible, twisted hook and critical cell are
those of Knop and Sahi. Theorem 5.1 and the resulting augmented-monomial
positivity theorem have no `sorry` dependencies.

* [Lemmas 5.2](StanleyConj/JackTableauRecursion.lean) and
  [5.3](StanleyConj/JackTableauRotation.lean) prove the transposition and
  rotation identities on fillings. These identify the generating function
  with [the recursively defined F](StanleyConj/JackNonsymmetric.lean).
* The proof of [Theorem 4.10](https://arxiv.org/pdf/q-alg/9610016#page=11)
  uses the orbit space, the span of the nonsymmetric polynomials indexed by the
  rearrangements of one composition. Its symmetric elements form a line. Lean constructs this space
  using [Knop's interpolation polynomials](https://arxiv.org/abs/q-alg/9603028)
  and the library's [Jack limit](StanleyConj/JackOrbitLimit.lean).
  The [monic limit](StanleyConj/JackOrbitMinimum.lean) gives `F` divided
  by the product of its twisted hooks. The [dimension bound](StanleyConj/JackOrbitBasis.lean)
  follows by specializing determinants of coefficient matrices.
* The [hook comparison](StanleyConj/JackOrbitHooks.lean) for the increasing
  rearrangement and the [squarefree count](StanleyConj/JackOrbitSquarefree.lean)
  give the coefficient `d!` in degree `d` ([Corollary 4.9](StanleyConj/JackOrbitNormalization.lean)).
  In Lean this fixes the scalar for the ordinary tableau sum in `d` variables.
  Stability gives the [symmetric identity](StanleyConj/JackCompositionTableau.lean)
  in any finite alphabet. Restricting the labels in the nonsymmetric sum then
  gives [Theorem 4.10 in coefficient form](StanleyConj/JackTailSpecialization.lean).
* For [Theorem 1.1](StanleyConj/JackIntegrality.lean), relabelling by
  permutations preserving the content gives [orbits](StanleyConj/JackTableau.lean)
  of size `u_μ` and preserves every critical cell. Summing one weight per
  orbit gives the polynomial in `ℕ[α]` after division by `u_μ`. The
  [vertical Pieri criterion](StanleyConj/JackTableauPieri.lean)
  gives the recurrence for the normalized tableau sums.

Lapointe–Vinet's Theorem 2 also has a proof from their Rodrigues identity (Theorem 1,
equation (14)). Lean constructs their creation operators over `ℤ[α]` and proves that
evaluating at the Jack parameter commutes with their ordered product. The theorem
`monomial_integral_of_rodrigues` takes equation (14) as an explicit hypothesis for
the given partition. See [JackRodrigues.lean](StanleyConj/JackRodrigues.lean).

Coefficientwise nonnegativity of the pairing is the additional claim in Stanley's
Conjecture 8.3. The Ben Dali–D'Adderio conjecture asks for nonnegative integer
coefficients of the normalized Macdonald coefficient. For arbitrary inputs Lean proves
polynomiality over `ℚ`. For [the L family](#macdonald-nonnegativity-for-ν--2-1k)
Lean also proves the nonnegative integer coefficients. See
[Stanley, Conjecture 8.3](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=35) and
[Ben Dali–D'Adderio, Conjecture 3](https://arxiv.org/html/2404.03904v2#S5.SS2).

## Shifted Jack products

Let `J#_μ` denote the integral shifted Jack function, the inhomogeneous function whose part
of top degree is `J_μ` and which vanishes at every other partition of size at most `|μ|`.
Write `G#` for the coefficient of `J#_λ` in `J#_μ J#_ν` multiplied by the output norm `j_λ`.
For **every triple**, `G#` is an integer Laurent polynomial in α. If both inputs are
nonempty, the size defect $d:=|\mu|+|\nu|-|\lambda|$ gives

```math
\alpha^{d-2} G^\# \in ℤ[\alpha].
```

This strengthens [Alexandersson–Féray, v1, Proposition 2, p. 4](https://arxiv.org/pdf/1912.05203v1#page=4)
from rational to integer coefficients. Coefficientwise positivity in their
Conjecture 1 remains open. For empty inputs the Laurent assertion still applies.

[The projections](StanleyConj/ShiftedJack.lean) remove the contributions of
smaller diagrams in order of size, following [Mickler, *Congruences*, v3,
§§2.1–2.3](https://arxiv.org/html/2606.17822v3#S2.SS1). Lean verifies the
product expansion and agreement with the ordinary Jack pairing in top degree.

**Proved, up to cited results.** The two [Laurent integrality proofs](StanleyConj/ShiftedJackMain.lean)
have disjoint [published inputs admitted in Lean](StanleyConj/ShiftedJackCited.lean).

* [Interpolation](StanleyConj/ShiftedJackInterpolation.lean) uses
  [Lassalle, §3, Theorem and Proposition 2](https://arxiv.org/pdf/math/0703487v2#page=7)
  and [Naqvi–Sahi–Sergel, Proposition 3.5 and Theorem C](https://arxiv.org/pdf/2104.08598v1#page=9).
  Subtracting the lift of the top component preserves the ordinary monomial lattice.
  The [intersection argument](StanleyConj/ShiftedJackBound.lean) obtains the stronger
  exponent bound assuming Alexandersson–Féray's rational polynomiality.
* [Jack characters](StanleyConj/ShiftedJackCharacters.lean) use
  [Ben Dali, v2, Corollary 3.6](https://arxiv.org/pdf/2402.14668v2#page=14).
  Each nonempty input contributes at least one power of α after clearing its
  denominator. This proves the stronger exponent bound directly.

### The shifted strong Stanley conjecture

**Proved, up to seven cited results.**
[Alexandersson–Mickler, v3, Conjecture 4.1, p. 23](https://arxiv.org/pdf/2309.13870v3#page=23)
asks for a hook product when the monic shifted Schur coefficient is one. To define this
coefficient, let $`P^\#_\rho`$ be the shifted Jack function whose part of top degree is
$`P_\rho`$. Take the coefficient of $`P^\#_\lambda`$ in $`P^\#_\mu P^\#_\nu`$ at $\alpha=1$.
When $|\lambda|=|\mu|+|\nu|$ it is $c_{T}$. The
[Lean theorem](StanleyConj/ShiftedStrongStanley.lean) gives one factor per cell, exactly
$|\lambda|$ upper hooks and $|\mu|+|\nu|$ lower hooks. Write $H_\rho$ for the product of the
lower hooks of $\rho$. [Monic multiplication](StanleyConj/ShiftedNormalization.lean) gives
the denominator $H_\mu H_\nu$ in the change from the integral to the monic basis. The paper
prints $H_\mu$ twice in this denominator, and with that denominator the hook-product test
fails already for the triple ((2),(1);(2)).

The [barred-tableau argument](StanleyConj/ShiftedMolev.lean) forces the
size defect to be zero or one. In defect zero the ordinary theorem applies.
In defect one the three shapes have a unique common removable box, and
[deleting it](StanleyConj/ShiftedSchurCut.lean) gives an ordinary
triple with Schur coefficient one. The converse holds as well.

The [Jack deletion identity](StanleyConj/ShiftedJackCut.lean) holds for
every coefficient, not only one, when the defect is one and the same box is
removable from all three shapes. A finite difference and vertical Pieri give
the hook ratios along the row and column of that box.
[Simultaneous prescription](StanleyConj/ShiftedAssignment.lean) puts all
denominator factors into one ordinary diagram. The deleted box is then
restored with two lower input hooks and one upper output hook.

The [proof note](notes/shifted_jack/shifted_strong_stanley.md) gives the identity and
the incidence calculation. The [seven admissions](notes/progress/shifted_strong_stanley.md#published-inputs)
are Molev’s double Schur rule, Lassalle’s shift and the five cited inputs of
the ordinary Conjecture 8.5. The shift alone suffices for the degree bound,
the integral-basis expansion and agreement in top degree. The interpolation
proof of Laurent integrality still uses Naqvi–Sahi–Sergel.

## Jack and Macdonald polynomials

**Proved.** The orthogonality and triangularity conditions determine the Jack polynomials
over `ℚ(α)` and the Macdonald polynomials over `ℚ(q,t)` uniquely. Lean also proves the norm formulas and the
Pieri rules. References in the table are to I. G. Macdonald,
[*Symmetric Functions and Hall Polynomials*](https://academic.oup.com/book/52932), 2nd ed.,
Chapter VI.

| Result | Lean declaration |
| --- | --- |
| Jack existence and uniqueness over `ℚ(α)`, §10 | [`SymFun.macdonald1995_vi_sec_10_jack_exists_unique`](StanleyConj/JackLimitMain.lean#L78) |
| Macdonald existence and uniqueness over `ℚ(q,t)`, (4.7) | [`SymFun.macdonald1995_vi_eq_4_7_exists_unique`](StanleyConj/MacdonaldExists.lean#L36) |
| Norm of the integral Jack form | [`SymFun.jackForm_jackJ_self`](StanleyConj/JackLimitMain.lean#L42) |
| Macdonald norm formula, (6.19) | [`MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds`](StanleyConj/MacNormFormula.lean#L377) |
| Macdonald vertical Pieri rule, (6.24)(iv) | [`macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds`](StanleyConj/MacVPieri.lean#L409) |
| Macdonald horizontal Pieri rule, (6.24)(i) | [`macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds`](StanleyConj/MacPieriHolds.lean#L46) |

Lean also proves the Macdonald eigen-equation (VI (4.15)), the vertical Pieri rule for Jack
polynomials of Knop–Sahi (Theorem 6.3), and Stanley's Theorem 6.1 (one-row Pieri rule) and
Corollary 3.5 (duality).

The Jack results are obtained from the Macdonald ones by the Jack limit
(`JackLimit*.lean`). Stanley's Theorem 6.1 and Corollary 3.5 are also proved directly over
`ℚ(α)`.

## Matveev–Wei, and the weight of a Stanley diagram

* Matveev and Wei ([arXiv:2301.06500v1](https://arxiv.org/abs/2301.06500v1)) treat triples
  with Kostka number one, for which exactly one semistandard tableau has shape $\nu$ and
  content $\lambda-\mu$. Their Theorem 1.4 gives the coefficient of $P_\lambda$ in
  $P_\mu P_\nu$ for Macdonald polynomials, and Lean proves it
  (`matveev_wei_2301_06500v1_thm_1_4_as_printed`). When the differences between successive
  rows of $\mu$ are large enough, Lean also proves a rule of ours that reads a weight-zero
  Stanley diagram from the tableau, with value the Macdonald coefficient (`mw_rule_holds`).
  In place of Kostka number one, both Lean statements assume the column condition of Matveev
  and Wei's Proposition 1.3, which that proposition shows to be equivalent.
* If the Macdonald coefficient is the value of a Stanley diagram `D`, then `D` has weight `0`.
  Lean proves this for every triple
  ([`weight_eq_zero_of_macPair_eq_value`](StanleyConj/WeightZero.lean#L283)).
* An exact [Sage computation](checks/jack_weight_counterexample.sage), not a Lean proof,
  shows that the Jack analogue is false. At `T = ((2), (2); (2, 2))`, the coefficient of
  `J_(2,2)` in `J_(2)²` is
  `2α²/((2α+1)(α+1))`. Multiplying by the squared norm of `J_(2,2)` gives the integral pairing
  `8α⁴(α+1)(α+2)`. A weight-`−1` diagram gives the former as a hook quotient and the latter as
  a hook product. The same triple also has weight-zero diagrams, so this does not contradict
  Conjecture 8.5.

## Geometric symmetries

The tangent cone of $𝔏$ at a torus-fixed point $I_{T}$ is the zero set of a homogeneous
ideal, the cone ideal, in coordinates on which the torus acts diagonally. The vertex of a cone
is the linear subspace of the vectors by which translation preserves its ideal. Three groups of
symmetries of the cone ideal appear below. Their definitions are those of §58.1 of our
unpublished positivity notes.

* The **geometric symmetry group** is the group of invertible linear maps of the ambient
  space that preserve the cone ideal.
* Fix a subgroup of diagonal matrices in the geometric symmetry group. The **geometric Weyl
  group** is the normalizer of this subgroup in the geometric symmetry group modulo its
  centralizer.
* A **frame** pairs the coordinates, two for each box of the triple, and marks one
  coordinate of each pair as upper. The **Weyl symmetry group** of a frame consists of the
  permutations of the coordinates that come from monomial symmetries of the cone and
  preserve the pairs.

[`GenGeometricWeyl.lean`](StanleyConj/GenGeometricWeyl.lean) proves that when the diagonal
subgroup has distinct characters on distinct coordinate lines, every element of its
normalizer is monomial, that is, a permutation matrix times a diagonal matrix. The action
on characters by inverse conjugation permutes the characters of the coordinates as the
element permutes the coordinate lines. For the full diagonal subgroup, the geometric Weyl
group is therefore isomorphic to the group of coordinate permutations of monomial
symmetries. The Weyl symmetry group of a frame is the subgroup of these permutations that
preserve its pairs ([`frameSymmEquiv`](StanleyConj/GenStanleyChambers.lean)). With a
compatible action on the weight lattice, Lean proves that the specialized multidegree is
invariant ([`UnionCorr.MonSymm.specialize_mdeg_invariant`](StanleyConj/GenGeometricWeyl.lean#L575))
with no assumption on the shapes of the partitions.

For $\nu=(2,1^k)$ and $\lambda/\mu$ a vertical strip in $n$ columns, write $C$ for the
Littlewood–Richardson coefficient $c_{T}$. Then $C=n-1$. The matrix variety of this family
has coordinates indexed by the rows and columns of an $n\times n$ lattice
([below](#the-hook-matrix-cone-for-c--3)). The torus of the triple acts on them through
characters assigned to the rows, the columns and one further character $\beta$. Our
unpublished report *The lattice group and the zeta characters from the tangent cone of the
union correspondence* (8 December 2026) calls these the **zeta characters** of the triple.

| Triple | Proved in Lean | Not proved in Lean |
|---|---|---|
| ν = (2,1^k), λ/μ a vertical strip in three columns, C = 2 | The matrix cone is the cone over Gr(3,6). The exterior cube of `GL₆` and the signed Plücker duality preserve it. The kernel of `GL₆` acting on the exterior cube consists of the scalar cube roots of unity. Both the full diagonal subgroup and the diagonal torus of the exterior cube give the geometric Weyl group `S_6 × Z_2`. The Weyl symmetry group of the Plücker frame, which pairs the coordinates of complementary subsets, is the whole of this group, and its action on characters is a substitution of the zeta characters. See [`S6GeometricWeyl.lean`](StanleyConj/S6GeometricWeyl.lean), [`S6ExteriorTorus.lean`](StanleyConj/S6ExteriorTorus.lean) and [`frameSymmC2`](StanleyConj/S6StanleySums.lean). | That these maps generate the whole geometric symmetry group, a linear form of Chow's theorem in Plücker coordinates (`PluckerLinearClassification`). |
| ν = (2,1^k), λ/μ a vertical strip in n ≥ 4 columns, C = n − 1 | [`stripGSGEquivOfCoeff`](StanleyConj/ZetaStripGSG.lean) identifies the geometric symmetry group of the matrix cone over ℂ. The formula is in the next subsection. For the matrix cone, the geometric Weyl group of the full diagonal subgroup and the Weyl symmetry group of the lattice frame, which pairs the entry `A_ij` with `B_ji` and the pivot coordinate a with b, both equal `(S_n × S_n) ⋊ Z_2`. The involution exchanges the two permutation factors. The matrix variety has the same monomial permutations. [`UnionCorr.WeylInv.latticeGroupY_le_frameSymm`](StanleyConj/ZetaStanleyChambers.lean#L50) shows that row permutations, column permutations and transposition preserve the pairs of the lattice frame. The class of the product ab of the two pivot coordinates is nonzero and has square zero. See [`ZetaStripWeyl.lean`](StanleyConj/ZetaStripWeyl.lean) and [`ZetaStripQuadrics.lean`](StanleyConj/ZetaStripQuadrics.lean). The action preserves the specialized cone factor. When transformed zeta characters are those of a triple of the family, they determine the parameters of that triple uniquely. | The identification of the tangent cone of a general triple with the matrix cone uses the germ comparison of our unpublished KTT note (Theorem 2.3). The theorem for the family does not assert that every transform of the zeta characters comes from a triple. |
| ((3,2,1),(2,2);(4,3,2,1)), which our notes call CASE2 | Our positivity notes (§58.10) propose a model of the tangent cone modulo its vertex: the ideal of 67 explicit quadratic forms in 32 coordinates. Its geometric Weyl group and Weyl symmetry group are the Weyl group of type `D_6`, of order 23,040 ([`UnionCorr.Case2.case2GeometricWeyl_card`](StanleyConj/Case2GeometricWeyl.lean#L50)). Each coordinate is labelled by an even subset of a six-element set. The action on these labels is a substitution of the zeta characters and preserves the specialized cone class. The zeta characters proposed in the notes determine the six parameters of a proposed family of triples that contains this one. See [`Case2GeometricWeyl.lean`](StanleyConj/Case2GeometricWeyl.lean) and [`frameSymmCase2`](StanleyConj/Case2StanleySums.lean). | That this model is the tangent cone modulo its vertex, and that a family of triples realizes the proposed characters. |

### The hook matrix cone for C ≥ 3

Let n = C + 1. The n × n lattice that indexes the coordinates of the matrix variety is a
rearrangement of boxes of the triple. Mickler's *Macdonald Littlewood–Richardson
coefficients via congruences* (`wall_factorization_2.tex`, 7 December 2026, Lemma 2.18 and
Definition 2.21) constructs it, starting from the staircase triple

```math
(\delta_C,(2,1^{C-1});\delta_{C+1}),\qquad \delta_r:=(r,r-1,\dots,1),
```

whose Littlewood–Richardson coefficient is C. For C = 2 it is $T_\star$.

![The staircase triple with C = 3, its boxes labelled, and the 4 by 4 lattice of its boxes](docs/hook-lattice.svg)

The figure shows C = 3, with the boxes labelled as in Lemma 2.18 of the manuscript. The
lattice has the box $b_0$ of the second input in the top-left corner, the boxes $c_{ij}$
with $i\ge 1$ of the output on and below the diagonal, and the boxes $a_{ji}$ of the first input above the
diagonal, where they are written $\bar a_{ji}$. The four grey boxes are not in the lattice.
The box $p$ is the pivot.

This lattice, and the matrix of the Macdonald monomials of its boxes defined below, which
has tropical rank one, led us to the matrix variety form of the union correspondence for
these triples ([How the geometry was found](#how-the-geometry-was-found)). For n ≥ 4 it
describes $`\mathrm{TC}_{T}`$, modulo its vertex, as the tangent cone at zero of the matrix
variety $Y_n$ of points $(a,A,B,b)$ defined below, where $a$ and $b$ are the two pivot
coordinates.

For a box with arm $a$ and leg $\ell$ write $M:=q^{a+1}t^\ell$. The upper Macdonald hook of the
box is $1-M$ and its lower hook is $1-tM/q$. Each lattice box $(i,j)$ has a monomial
$M_{ij}$. On and below the diagonal $M_{ij}$ is the monomial $M$ of the box, so that its
upper hook is $1-M_{ij}$. Above the diagonal the lower hook of $a_{ji}$ is $1-M_{ij}^{-1}$.
For the staircase triple $M_{ij}=q^{i-j+1}t^{i-j}$.

For any triple of the family, Lemma 2.18 of the manuscript names the corresponding boxes.
Count the rows and columns of a diagram from one, and number the columns of the strip λ/μ
from the left starting at zero. Let column $j$ of the strip be column $\gamma_j$ of the
diagram, with boxes in rows $\tau_j$ to $\varrho_j$. Proposition 2.24 of the manuscript
proves that

```math
M_{ij}=\zeta^{\mathrm r}_i\,\zeta^{\mathrm c}_j,\qquad \zeta^{\mathrm r}_i:=q^{\gamma_i}t^{-\tau_i},\qquad \zeta^{\mathrm c}_j:=q^{1-\gamma_j}t^{\varrho_j}.
```

The exponents of the $M_{ij}$ therefore form a matrix of tropical rank one, and the hooks
of the $n^2$ lattice boxes depend on $2n-1$ parameters (Proposition 2.25). Lean proves
these expressions for the hooks for every vertical strip in n columns
([`UnionCorr.Hook21Mac.lower_triangle` and `upper_triangle`](StanleyConj/Hook21BddSquare.lean)).
In place of $b_0$ it uses the bottom box of the first strip column of the output, which has
the same monomial. The row and column characters $`\zeta^{\mathrm r}_i`$ and
$`\zeta^{\mathrm c}_j`$ are the zeta characters. In the indexing of the report on zeta
characters cited above, the torus of the triple acts on the entry in row i and column j of
the matrix A defined below with the weight of $`M_{ij}`$ (Theorem 3.1 and Corollary 3.2 of
the report).

**Wall factorization.** Mickler found this lattice in work on the family $\nu=(2,1^k)$ from
March to August 2026. The draft *Macdonald Littlewood–Richardson coefficients via
subdivision algebra* (`macd.tex`, 2 August 2026) arranges the boxes of the staircase triple
in the lattice and records that the exponents of the $`M_{ij}`$ form a matrix of tropical rank
one. It proposes a formula for the core of the triple, the factor of the Macdonald coefficient that
remains after the exterior and observer factors are removed. For Jack polynomials the core
is $P_C$. The formula is built from the subdivision algebra of Mészáros (*Root polytopes,
triangulations, and the subdivision algebra* I and II, Trans. Amer. Math. Soc. 363 (2011)).
The manuscript *Wall factorization from a fractional subdivision* (`wall_factorization.tex`,
14 August 2026) conjectures that for every triple of the family the core is, up to a
monomial unit, a product of hooks on each of the $n^2$ lattice walls $`M_{ij}=1`$ and on the
wall where the lower hook of the pivot box $p$ vanishes. It derives this factorization at
each wall where the pivoted triple has Schur coefficient one and the hooks of its Jack
diagram match those of a diagram of the triple, box by box, modulo the hook that vanishes on
the wall. The derivation assumes
[Mickler's pivot congruences](#macdonald-laurent-and-pivot-congruences) and the Macdonald
form of Conjecture 8.5 for the pivoted triple. Lean now proves the pivot congruences, and
the Macdonald form of Conjecture 8.5 up to its five cited results. The manuscript constructs
a lattice factor in the variables $`x_{ij}=\eta M_{ij}/(1-M_{ij})`$, with $\eta=1-t/q$, and
checks by computer that it has the required wall factorization at every lattice wall for
n = 3, …, 6. The December version proves this (`wall_factorization_2.tex`, Theorem 5.1,
using the triangulations of Theorem 4.18). *Hidden Structure* had treated $T_\star$ through
all ten of its boxes, in the Petersen model. The lattice gives a description that is the
same for every C.

Now let n ≥ 4. Write a and b for the two pivot coordinates and A and B for n × n
matrices. The matrix variety $Y_n$ is the closure of the set of points with $b\ne 0$,
$A=\mathrm{adj}(B)/b$ and $a=-\det(B)/b^2$. By Theorem 2.3 of our unpublished KTT note,
the tangent cone of $𝔏$ at $I_{T}$ modulo its vertex is the tangent cone of $Y_n$ at zero
modulo its vertex. Let P(n,n) denote the quotient of two copies of GLₙ by their common
scalar matrices. The group of complex linear symmetries of the scheme tangent cone of $Y_n$
at zero is

$$ (ℂ^d,+)\rtimes\left((P(n,n)\times(ℂ^\times)^2)\rtimes C_2\right),\qquad d=2n^2+\binom{n}{2}^2. $$

Here d is the number of independent additive parameters described below.
[`mem_linSymm_iff_normalForm`](StanleyConj/ZetaStripClassification.lean) tests membership in
this group. After removing changes of bases and simultaneous transposition, the map is

$$ (a,A,B,b)\longmapsto(va+\ell(A), A, vwB+R(A)+bN, wb). $$

The scalars v and w are nonzero, ℓ is any linear functional, N is any constant
matrix and R is the gradient, for the trace form, of a linear combination of the 2 × 2 minors
of A. The [shear isomorphism](StanleyConj/ZetaStripParameters.lean) gives independent
additive coordinates on these three parameters. [Transposition](StanleyConj/ZetaStripGSG.lean)
interchanges the two basis changes and takes their inverse transposes. The proof
uses the nonzero class of ab and works directly with the scheme ideal.
[`tcYNoLinear` and `vertSet_eq_zero`](StanleyConj/ZetaStripVertex.lean)
show that for n ≥ 3 the matrix cone spans the ambient space and has zero vertex. The
[written proof](notes/geometric_symmetries/hook_matrix_cone.md) also discusses the geometric reduction and
the separate question of generators for the ideal.

### Weyl invariance in K-theory

[`GenGeometricWeyl.lean`](StanleyConj/GenGeometricWeyl.lean) proves that a monomial symmetry
with a compatible automorphism of the weight lattice fixes the `K`-polynomial coefficient by
coefficient under reindexing. Consequently the evaluated `K`-polynomial is invariant under
the induced action on character specializations. Neither result uses `sorry`.

In this section and in [Jack to Macdonald](#jack-to-macdonald), the **normalized Macdonald
coefficient** (`normalizedMacPair`) is the Macdonald coefficient divided by the sign and
monomial of Claim K. It is not the normalization of Ben Dali and D'Adderio in
[the conjectures](#the-conjectures). The **relative cone `K`-polynomial** is the
specialized `K`-polynomial of the tangent cone divided by that of the tangent space of the
chart (`corrRestrK`). [`UnionMacWeyl.lean`](StanleyConj/UnionMacWeyl.lean) identifies the two.
Suppose that two triples with $|\lambda|=|\mu|+|\nu|$ have relative cone `K`-polynomials
given by the same model at characters related by its Weyl group. Then their normalized
Macdonald coefficients agree. There is no hypothesis on hooks or chambers. The comparisons with the model
and Claim K for all triples (`UnionMacAll`) are explicit hypotheses. The library's proof of
Claim K for all triples uses [the K-theoretic Grojnowski union theorem](#the-k-theoretic-grojnowski-union-theorem)
with its two cited inputs.

### The equivariant Macdonald coefficient

For every triple the [equivariant Macdonald coefficient](notes/geometric_symmetries/equivariant_macdonald.md)
$`G_T(q,t,\zeta)`$, a name of ours, is the torus character of the union
tangent cone in the tangent space, multiplied by the signed monomial of
Claim K at matching sizes and zero otherwise. Before choosing a torus,
`UnionCorr.ConeTor.torEuler` is the alternating sum of the
finite-dimensional algebraic Tor representations of the full stabilizer.
Lean computes these Tor groups by an explicit Koszul resolution of the
residue field and does not compare them with Mathlib's Tor. The
[restriction of `torEuler` to any compatible diagonal subgroup](StanleyConj/UnionMacTorRestriction.lean)
is the geometric K-character. Theorem `UnionCorr.ConeTor.restrict_macdonaldClass`
multiplies by the signed monomial, extends scalars and gives the
equivariant Macdonald coefficient.
The [free resolution](StanleyConj/UnionMacTorResolution.lean) and restriction
theorems have no admissions and use no reductivity hypothesis.

[`UnionCorr.equivariantMacPair_weyl`](StanleyConj/UnionMacEquivariant.lean)
proves coefficientwise invariance for a diagonal subgroup with a compatible
character lattice. Repeated weights are allowed. When the coordinate
characters generate that lattice, [the normalizer determines the action](StanleyConj/GenGeometricWeylK.lean).
The [comparison with chart coordinates](StanleyConj/UnionMacEquivariantCone.lean)
and Weyl invariance have no admissions. Restricting the characters to the torus of the plane,
the physical specialization, recovers the Macdonald coefficient $`G_T(q,t)`$ for every triple
(`UnionCorr.evalEquivariantMacPair_physical`).
This uses the two cited Haiman inputs through Claim K.

**Component characters and the flow polytope.** Suppose that $\nu\subseteq\lambda$ and
$c_{T}>0$. The components of $\lambda/\nu$ are its pieces connected through edges of boxes.
Give each component its own scalar, in addition to the torus of the plane. Only the ratios
of these scalars matter.
[The component formula](notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md)
writes the resulting equivariant coefficient as an endpoint factor times a signed sum over
the lattice points of [the flow polytope](#the-flow-polytope-of-a-triple). The lattice
points and their signed weights are those of the formula for $`G_{T}`$. The nodes change:
each growing column multiplies its sink node by the scalar of its component and divides its
source node by that scalar. The endpoint factor also changes.

The proof moves the components apart. Inserting empty columns between successive components
gives a new triple for each choice of the numbers of columns, called the gaps, and the
formula for $`G_{T}`$ applies to each of these triples. The formula for the scalars follows by
interpolation once the cones are compared. The hypothesis `SliceTransport` states this
comparison: for every choice of gaps, the cone of $T$ and the cone of the new triple become
isomorphic, compatibly with the gradings, after free coordinates are added to both, and
their ambient weights agree up to two explicit lists.

* [`MacdonaldFlow.Component.component_polytope_sum`](StanleyConj/MacdonaldFlowEquivariant.lean)
  proves the formula for any grading of the cone that satisfies `SliceTransport`.
* [`MacdonaldFlow.Component.exists_sliceTransport`](StanleyConj/MacdonaldFlowSliceTransport.lean)
  constructs such a grading for every triple with $c_{T}>0$. For nonempty inputs,
  [`MacdonaldFlow.Component.exists_component_polytope_sum`](StanleyConj/MacdonaldFlowSliceTransport.lean)
  then proves the formula with no hypothesis on the cone.
* The construction takes the grading from the window germ theorem
  ([`exists_window_split`](StanleyConj/MacdonaldFlowWindowTransport.lean)) and compares the rings
  (`WindowSplit.transport_maps`). It then matches the ambient weights
  ([`WindowSplit.physicalBalance`](StanleyConj/MacdonaldFlowPhysicalBalance.lean) and
  [`WindowSplit.generatorBound`](StanleyConj/MacdonaldFlowSliceTransport.lean)).

The construction uses the cited nested-pair irreducibility theorem of Gangopadhyay, Rasul and
Sebastian, through the window germ theorem. The formulas also use the two Haiman inputs above.
When all the scalars are equal, or there is only one component, the endpoint factor is the
ordinary one and no comparison of cones is needed.

**The family `ν = (2, 1^k)`.** Let T be an L-shaped triple: $\nu=(2,1^k)$ and
$\lambda/\mu$ is a vertical strip of k + 2 boxes in n ≥ 3 columns. The
[Macdonald form of `jackLink`](StanleyConj/Hook21MacKLink.lean), `UnionCorr.Zeta.kMacLink`,
proves that there are a sign and integers i, j with

```math
G_T(q,t)=\pm\,q^{i}t^{j}\,F_T\,O_T\,\mathcal K(\mathcal P_n)(\zeta_T).
```

Here $F_T$ is the Macdonald exterior factor (`extProdMac`), $O_T$ is the observer factor
(`obsMac`) and $`\mathcal K(\mathcal P_n)(\zeta_T)`$ is the K-polynomial of the variety
$\mathcal P_n$ at the zeta characters of T. This $\mathcal P_n$ is not a flow polytope. It is
the closure of the set of points $(A,B,b)$ with $b\ne 0$, $\det B=0$ and
$A=\mathrm{adj}(B)/b$, and it is the section $a=0$ of the matrix variety $Y_n$. For
n ≥ 3, $\mathcal P_n$ and $Y_n$ have the same K-polynomial and the same multidegree
(`UnionCorr.ynClassEq_of_detColon`, with `UnionCorr.detColon`).
In the Jack limit the K-polynomial becomes the multidegree of $\mathcal P_n$, which is $\pm P_C$ (`Geo.classP_eq_eps_PC`) for
the factor $P_C$ of [`jackLink`](#conjecture-83-for-ν--2-1k). The proof combines
Claim K with the isomorphisms of tangent cones behind `jackLink`
(`UnionCorr.Zeta.kClassStrip`). It depends on the nested-pairs input and the two Haiman
inputs.

The [equivariant Macdonald note](notes/geometric_symmetries/equivariant_macdonald.md#6-the-core-formula)
states a *core formula* (ours, 17 December 2026),

```math
G_T(q,t)=F^{\mathrm{win}}_T\,G_{\mathrm{core}(T)}(q,t,\zeta_T),
```

where $`F^{\mathrm{win}}_T`$ is a signed monomial times $F_T$ and
$`\mathrm{core}(T)=(\delta_C,(2,1^{C-1});\delta_{C+1})`$ with C = n − 1. The
equivariant coefficient of the core replaces the observer factor and the K-polynomial.
The note derives the formula from `kMacLink` and a torus action on the tangent cone of the
core. The action needs the plane weights of the linear equations of the tangent space of
the core. Corollary 6.3 (ii) of our union correspondence note derives them for every C from
its staircase theorem. Lean does not use that theorem and derives them from a balance of
characters (`UnionCorr.Zeta.Balance.charBalance`). Lean states the description of the tangent
cone of the core that the derivation uses as `UnionCorr.Zeta.IsCoreGrading` and proves the core
formula from it ([`UnionCorr.Zeta.coreFormula`](StanleyConj/Hook21CoreFormula.lean)).
`IsCoreGrading` describes tangent coordinates of the core with a grading by the torus of $Y_n$
and the plane torus, for which the K-polynomial of the cone is the Euler product of the linear
equations times
$`\mathcal K(\mathrm{TC}_0Y_n)`$. Under it Lean also proves

```math
G_{\mathrm{core}}(q,t,\zeta)=K\,O(\zeta)\,\mathcal K(\mathcal P_n)(\zeta),
```

with K the signed monomial of Claim K and $O(\zeta)$ the Euler product of the linear
equations (`UnionCorr.Zeta.evalEquivariantMacPair_core`). Lean constructs such a grading for
every n ≥ 3 ([`UnionCorr.Zeta.coreEquivariantK`](StanleyConj/Hook21CoreGrading.lean)), in
coordinates of the tangent space in which the torus of $Y_n$ acts diagonally, so it proves the
core formula with no hypothesis on the core (`UnionCorr.Zeta.coreFormula_exists`). The
construction cancels the affine space factors in the isomorphisms behind `jackLink` at the
core: $`\mathrm{TC}_0Y_n`$ is translation invariant along the coordinates of $Y_n$ whose images involve free coordinates, so
it is extended from an ideal in the other coordinates
(`UnionCorr.Lineality.eq_map_comap_of_pderiv_mem`). `coreFormula_exists` uses
the same three admitted inputs as `kMacLink`, and `coreEquivariantK` uses only the nested-pairs
input.

The note conjectures that the equivariant coefficient of the core is nonnegative in a hook
form. For this family the statement is `Geo.KWindowNonneg n`, an expansion of
$\mathcal K(\mathcal P_n)$ into products of hooks, which Lean proves for n = 2
(`Geo.kWindowNonneg_two`). It is open for n ≥ 3. The
[specialization theorem](StanleyConj/Hook21MacKLink.lean)
`UnionCorr.Zeta.macPair_hook21_hookNonneg_of_kWindowNonneg` proves that
`Geo.KWindowNonneg n` implies the following at every L-shaped triple with n strip columns:
$`G_T/(F_T\,O_T)`$ is a signed monomial times a sum of products
$`q^at^b\prod_m(q^{a_m}t^{b_m}-1)`$ with exponents in ℕ and no factor with
$`(a_m,b_m)=(0,0)`$. It uses the same three admitted inputs as `kMacLink`. Macdonald
nonnegativity for these triples is already proved without admissions by the algebraic route of
[Macdonald nonnegativity for `ν = (2, 1^k)`](#macdonald-nonnegativity-for-ν--2-1k).
The specialization theorem gives a second route, conditional on `Geo.KWindowNonneg n`, in
which the expansions at all triples with n strip columns come from one expansion of
$\mathcal K(\mathcal P_n)$.

## The hook flow polytope

In this section the hook is the first input, $\mu=(2,1^k)$, and λ/ν is a vertical strip in
n columns. The Macdonald coefficient is symmetric in its inputs, so this is the family of
[the matrix variety](#how-the-geometry-was-found) with the roles of μ and ν exchanged. It is
the case R = s = 1 of [the flow polytope of a triple](#the-flow-polytope-of-a-triple).

**How the polytope was found.** The hooks that vary with the window form an n × n matrix
$t_{ij}=a_i+b_j$ of tropical rank one. This matrix led in two directions. The first led to
the matrix variety and then to the tangent cones $\mathrm{TC}_{T}$ of the union
correspondence. The second came from Mickler's draft *One decomposition and two kernels*
(`hidden_structure_2/two_kernels.tex`, commit `7c8c884` of 10 August 2026), which assigns a
**Mészáros variable** to each box e, $x_e=1/t_e$ in the Jack case. In the lattice case,
which includes the Macdonald case, $\zeta_e=e^{-t_e}$ and $`x_e=\eta\,\zeta_e/(1-\zeta_e)`$
for a parameter η. Suppose that $t_b=0$, or $\zeta_b=1$, at one box b. For each rectangle
with b as a corner, let e and e′ be the corners in the row and the column of b and f the
opposite corner. The draft shows that the variables of the other boxes then satisfy

```math
x_e\,x_{e'}=x_f\,(x_e+x_{e'}+\eta),
```

with η = 0 in the Jack case. Lean proves this relation in both cases, together with the
draft's four-term relation for the rectangles that avoid b. This is the relation of the
subdivision algebra of Mészáros
(*Root polytopes, triangulations, and the subdivision algebra* I and II, Trans. Amer. Math.
Soc. 363 (2011)) with parameter η. In Mészáros's theory, each application of the relation
subdivides a root polytope. So the two cases suggested a single construction on a polytope,
with parameter η, in which η = 0 gives the Jack case. In the Macdonald case $\eta=1-t/q$.

**The root polytope.** Mickler's manuscript *Macdonald Littlewood–Richardson coefficients
via congruences* (`hidden_structure_2/wall_factorization.tex`, version of 5 September 2026)
works on the cone in $ℝ^{2n}$ spanned by the vectors $\mathbf e_i+\mathbf e_{n+j}$, one for
each box. It is the cone over the root polytope of the complete bipartite graph $K_{n,n}$.
Postnikov introduced root polytopes of bipartite graphs (*Permutohedra, associahedra, and
beyond*, IMRN 2009, §12). Our main reference for them was Kálmán and Postnikov, *Root
polytopes, Tutte polynomials, and a duality theorem for bipartite graphs*, Proc. Lond. Math.
Soc. 114 (2017), cited here in the numbering of arXiv:1602.04449v1. For a bipartite graph G
they define the root polytope $Q_G$ as the convex hull of the vectors
$\mathbf i_e+\mathbf i_v$ over the edges ev of G (Definition 3.1). For $K_{n,n}$ it is the
product of two (n − 1)-simplices (Example 3.2). In their §3 the simplices spanned by
vertices of $Q_G$ correspond to the forests of G, and the maximal ones to the spanning trees.
Lemma 3.3 describes the lattice points of a dilated simplex. Lemma 3.4 says when the
simplices of two spanning trees meet in a common face, and Theorem 3.10 shows that all
triangulations of $Q_G$ have the same h-vector. The lattice points (r, c) of the cone with
$\sum_i r_i=s$ are the lattice points of $`s\,Q_{K_{n,n}}`$.

**The flow polytope.** For the hook, the
[flow polytope](#the-flow-polytope-of-a-triple)
of the triple has one intermediate vertex. Its flows go from the n growing columns of λ, as
sources, to the same columns, as sinks, either through the intermediate vertex or along
direct edges of capacity one. Lean proves that its tangent cone at the origin is the
product of an orthant, for the direct edges, and the cone over $Q_{K_{n,n}}$, for the flows
through the vertex.

**The Macdonald case.** Write $M_e$ for the monomial of the box e at the triple, so that
the upper and lower hooks of the box are $1-M_e$ and $1-BM_e$ with B = t/q. The master sum
$\Phi_n$ of the manuscript (`def:master`) is the sum over the lattice points m of the cone
of $\eta^{v(m)}$, where v(m) is the number of nonzero coordinates of m, times a
multiplicative kernel whose value at the generator of the box e is $M_e$. Lean proves the
manuscript's triangulation expansion (`thm:triexpansion`). For every triangulation of the
cone,

```math
\Phi_n=\sum_{G}\eta^{c(G)}\prod_{e\in G}x_e ,
```

where G runs over the faces of the triangulation, including the empty face, and c(G) is the
number of connected components of G. Lean proves a form of this identity cleared of
denominators. A sign-reversing involution on the lattice points of the bounded flow polytope
reduces the signed sum there to the sum over the open faces of the triangulation. The cleared
form, which also holds on the walls $M_e=1$, and its proof are ours. From it Lean proves the
manuscript's wall factorization (`thm:gwallsub`), which the manuscript states without proof.
At $M_b=1$ the cleared lattice factor is the product of the lower hooks $1-BM_e$ at the boxes
of the row and the column of b, including $1-B=\eta$ at b, and the upper hooks $1-M_e$ at the
other boxes.

When $\nu\subseteq\lambda$ and $|\lambda|=|\nu|+k+2$, Lean proves that
the Macdonald coefficient $G_{T}$ is an explicit endpoint factor times a face sum of the same kind. Suppose
in addition that ν is nonempty and $c_{T}>0$. Then, with Claim K, Lean proves that there is a
graded presentation of $`\mathrm{TC}_{T}`$ in which this face sum is $`q\,t^{(k+2)(k+3)/2}`$
times the K-polynomial of $`\mathrm{TC}_{T}`$ in the ambient representation $`𝒱_1`$. This
joins the two directions described at the start of this section: the face sum built from the
Mészáros variables computes the K-polynomial of the tangent cone.

**The Jack case.** Lean obtains the Jack forms from the Macdonald identities by a
degeneration, which is ours. Work over Laurent series in ε with rank-one monomials
$M_{ij}=(1-a_i\varepsilon)(1+b_j\varepsilon)^{-1}$ and $B=1+\beta\varepsilon$, so that
$\eta=-\beta\varepsilon$, $1-M_e=\varepsilon t_e+O(\varepsilon^2)$ and
$1-BM_e=\varepsilon(t_e-\beta)+O(\varepsilon^2)$. In the Jack limit of the hooks of the
manuscript, with β = α − 1, $t_e$ is the upper Jack hook and $t_e-\beta$ the lower Jack
hook. The face sum cleared of denominators is divisible by $\varepsilon^{n^2}$, and its
coefficient of $\varepsilon^{n^2}$ is

```math
J_D=n\prod_e t_e+\sum_{G}(-\beta)^{|G|}\prod_{e\notin G}t_e ,
```

where G runs over the nonempty faces of the triangulation D with one connected component.
When every $t_e$ is nonzero, $J_D$ is $\prod_e t_e$ times the manuscript's lattice factor at
η = 0 in the variables $x_e=-\beta/t_e$, which are those of its volume case (`def:kernel`).
Lean proves that $J_D$ is the same for every triangulation. When $t_b=0$, Lean proves that
$J_D$ is the product of −β, the lower hooks $t_e-\beta$ at the other boxes of the row and the
column of b, and the upper hooks $t_e$ at the remaining boxes. If also β ≠ 0 and the other
$t_e$ are nonzero, dividing by $-\beta\prod_{e\ne b}t_e$ gives the Jack form of the
manuscript's `thm:wallfacttri`: the coefficient of $x_b$ in the lattice factor at η = 0 is
the product of $1+x_e$ over the other boxes of the row and the column of b. So the Jack case
is the case η = 0 of the construction, as the subdivision algebra suggested.

For a triangulation, the volume sum of the manuscript (`thm:volume`) is the part of the
lattice factor at η = 0 of degree 2n − 1, which consists of the terms of the spanning trees
of $K_{n,n}$. The manuscript obtains it by integrating the kernel $e^{-\xi}$ over the cells
of a subdivision, where ξ is the linear form whose value at the generator of the box e is
$t_e$. Lean proves this for every triangulation D, when n > 0 and every $t_e$ is a positive
real number:

```math
(-\beta)^{2n-1}\int_{\nabla_n}e^{-\xi(m)}\,dm=\sum_{T}\ \prod_{e\in T}x_e ,
```

where T runs over the faces of D with 2n − 1 boxes and the integral is for Lebesgue measure on
the span of the cone, normalized by its lattice. The change of variables on each face uses
the unimodularity of the faces, the signed form of Lemma 3.3 of Kálmán and Postnikov. The
proof is ours. The left side does not involve D, so the volume sum is the same for every
triangulation, as the manuscript deduces. Over an infinite field, Lean also proves that every
coefficient of $J_D$ as a polynomial in β is the same for every triangulation, which gives
the same conclusion without the integral. A similar comparison of
coefficients in the Bernstein basis shows that the number of faces with j boxes and c
components is the same for every triangulation. Summed over c, these counts are determined
by the h-vector, which is the same for all triangulations by Theorem 3.10 of Kálmán and
Postnikov, and we expect the refinement by c to follow from known results on unimodular
triangulations. Lean proves that the Jack pairing
is the limit of the Macdonald coefficient. To write the Jack pairing of the family as a Jack face
sum, Lean would also need the Jack limits of the endpoint factor and of the weights of the
faces, which are not yet proved.

**Component characters.** Suppose that $\lambda/\nu$ is a vertical strip of $k+2$ boxes in
n ≥ 3 columns. Give each component of the strip its own scalar, as in
[the equivariant Macdonald coefficient](#the-equivariant-macdonald-coefficient). The monomial
$M_e$ of a box is then multiplied by the ratio of the scalars of its row and its column, and
Lean proves that each lattice point has the monomial that Mickler's kernel gives it. The
manuscript's **active factor** is an explicit expression in the master sum of a triangulation.
Lean constructs one grading of the cone for which, for every triangulation, the equivariant
coefficient is the active factor times the endpoint factor and an explicit product of
binomials and a signed monomial
([the formula](notes/geometric_symmetries/component_twists/formalization.md#hook-specialization)).

The identities for the kernel and for the active factor have no admissions. The K-polynomial
comparison uses Claim K and through it two cited theorems of Haiman. The
component character formula also uses the cited nested-pair theorem of
Gangopadhyay, Rasul and Sebastian. The remaining results below have no
admissions. Whether the faces index a
free resolution of $\mathrm{TC}_{T}$ is open
([chain cancellation](notes/inprogress/macdonald_flow_polytope/hook_chain_cancellation.md)).
The [hook comparison](notes/inprogress/macdonald_flow_polytope/hook_triangulation.md) gives the
proofs.

| Result | Lean |
| --- | --- |
| Root polytope of $K_{n,n}$ as a product of simplices | [`MacdonaldFlow.Hook.mickler2026_rootPolytope_eq_product`](StanleyConj/Hook21FlowPolytope.lean) |
| Triangulation expansion | [`MacdonaldFlow.Hook.Triangulation.mickler2026_triangulation_expansion`](StanleyConj/Hook21FlowMeszaros.lean) |
| Wall factorization | [`MacdonaldFlow.Hook.mickler2026_lattice_wall_factorization`](StanleyConj/Hook21FlowPivot.lean) |
| Macdonald coefficient as a face sum | [`MacdonaldFlow.Hook.macPair_eq_faces`](StanleyConj/Hook21FlowPairing.lean) |
| [Component character and Mickler’s active factor](notes/geometric_symmetries/component_twists/formalization.md#hook-specialization) | [`MacdonaldFlow.Hook.exists_equivariant_mixed_active`](StanleyConj/Hook21FlowComponentFormula.lean) |
| Face sum and K-polynomial, with Claim K | [`MacdonaldFlow.Hook.exists_presentation_faces`](StanleyConj/Hook21FlowCone.lean) |
| Jack face sum for every triangulation | [`MacdonaldFlow.Hook.Triangulation.jackFaceSum_eq`](StanleyConj/Hook21FlowJack.lean) |
| Jack wall factorization | [`MacdonaldFlow.Hook.Triangulation.jack_wall_factorization`](StanleyConj/Hook21FlowJack.lean) |
| Jack wall factorization in Mészáros variables | [`MacdonaldFlow.Hook.Triangulation.jack_meszaros_wall_factorization`](StanleyConj/Hook21FlowJack.lean) |
| Subdivision-algebra relations of the Mészáros variables | [`MacdonaldFlow.Hook.mickler2026_lattice_triangle_relation`](StanleyConj/Hook21FlowSubdivisionAlgebra.lean) |
| Volume theorem for every triangulation | [`MacdonaldFlow.Hook.Triangulation.mickler2026_volume_expansion`](StanleyConj/Hook21FlowVolume.lean) |
| Volume sum for every triangulation | [`MacdonaldFlow.Hook.Triangulation.jackVolumeSum_eq`](StanleyConj/Hook21FlowJack.lean) |
| Face counts for every triangulation | [`MacdonaldFlow.Hook.Triangulation.faceCount_eq`](StanleyConj/Hook21FlowFaceCounts.lean) |

## Jack to Macdonald

These statements do not restrict the shapes of the input partitions. They use the frames
and Weyl symmetry groups of [Geometric symmetries](#geometric-symmetries). The **frame
torus** of a frame acts on the upper coordinate of each box by a character $t_b$ and on the
other coordinate by $c-t_b$, with one character $c$ common to all boxes. A chamber is a
class of generic weights with the same initial ideal of the cone
([Stanley sums of chambers](#stanley-sums-of-chambers)).

| Result | Lean status |
|---|---|
| Evaluation at chambers and transport by the Weyl symmetry group | [`GenStanleyChambers.lean`](StanleyConj/GenStanleyChambers.lean) proves that the Weyl symmetry group reindexes the `K`-polynomial of the initial ideal in the grading of the frame torus. After specialization to a coarser grading that contains the scalings, every chamber gives the same `K`-polynomial. [`UnionMacWeyl.lean`](StanleyConj/UnionMacWeyl.lean) identifies that `K`-polynomial with the normalized Macdonald coefficient, assuming Claim K and the comparison with the relative cone. No Stanley expansion is needed. |
| Schur normalization of Stanley sums (Mickler, Proposition 2.13 of `wall_factorization_2.tex`) | [`MacStanleySchur.lean`](StanleyConj/MacStanleySchur.lean) sets `t = s² q` and takes the constant term in `q`. The two weight-shifted Laurent sums of an inversion-symmetric representing sum both equal the Schur LR coefficient. Differentiation at `s = 1` gives the weight-zero condition for every Stanley sum that represents the pairing. |
| The exterior factor of the window germ theorem | [`WindowMac.lean`](StanleyConj/WindowMac.lean) proves that, given the window germ theorem for tangent cones and Claim K, the normalized Macdonald coefficient is a ratio of the Euler factors of the two ambient weight sets of that theorem. The ratio includes the character of the shift of rows after empty rows are deleted. Common factors are cancelled in the grading refined by the total degree, before evaluation. The theorem needs that no weight of the remaining denominator restricts to the trivial character of the two-dimensional torus. Lean proves the window germ theorem for tangent cones with one admitted result for [nested pairs in charts](StanleyConj/WGANested.lean), and proves Claim K from the K-theoretic Grojnowski union theorem. [`WindowDEval.lean`](StanleyConj/WindowDEval.lean) also proves three identities of §65 of our positivity notes for the hook factors of windowing as identities of rational functions in ε₁ and ε₂: invariance under translation, the case of a connected strip, and Proposition 65.2 of the notes. |
| Pivot congruences | [`UnionMacWalls.lean`](StanleyConj/UnionMacWalls.lean) derives the congruences for the ordinary Macdonald coefficient from the shifted congruences of *Congruences* by taking top homogeneous parts. Under Claim K it gives the corresponding congruences for the relative cone `K`-polynomials. The geometric route instead assumes that the cone classes are the restrictions to the projective line of the pivot ([`wallConeK_pivot_of_edge`](StanleyConj/UnionMacWalls.lean#L303)). On paper this follows from the edge lemma for that line and the restrictions of the class of the structure sheaf of the union to the fixed points (union note, appendix on the pivot congruences). Lean computes these restrictions at matching triples with nonempty inputs as alternating Tor characters ([`UnionCorr.UnionResolutionChart.torEuler_eq_corrRestrK`](StanleyConj/UnionFKJetComparison.lean#L123), given Haiman's Theorem 1). No published proof of this K-theoretic restriction at these points was found. The specialization and the determinant correction are proved. The extension to higher cyclotomic factors assumes a geometric congruence for the fixed components. The four wall identities for the `K`-polynomials of the two lattice varieties of the L family (positivity notes, Proposition 17.3) are separate identities of the cone model ([`GeoKWalls.lean`](StanleyConj/GeoKWalls.lean)). |
| Obstruction to expansions in the frame torus | [`MacStanleySums.lean`](StanleyConj/MacStanleySums.lean) proves that, after a monomial shift, an expansion with one hook per box in the characters of the frame torus allows only two consecutive exponents of each box character. Three distinct exponents, or two exponents that differ by at least two, rule out such an expansion. Exact computations find these obstructions in the representative chambers of the five orbits with edges for C = 2 ([below](#stanley-sums-of-chambers)) and in the 250 representatives of a chamber walk for ((3,2,1),(2,2);(4,3,2,1)). The computations of exponents are not Lean proofs about those initial ideals. |

The Jack dimension criterion
([`FrameSums.degeneration_nonneg_of_dim_eq`](StanleyConj/GenStanleySumsConj.lean)) has no
hypothesis on the shapes of the partitions. It requires a positively graded homogeneous
prime ideal, a chamber, and that the sum of the two section dimensions equals the dimension
of the cone. This is a multidegree result and uses the cited multidegree positivity
theorem. The chamber `K`-polynomial includes intersection data absent from the
top-dimensional cycle, so this argument gives no general Macdonald positivity theorem. The
obstruction above concerns expansions in the characters of the frame torus, whose grading is
finer than that of the torus of the triple. It does not rule out Macdonald hook identities
at the characters of an individual triple.

## Stanley sums of chambers

Fix a frame. A weight on the coordinates is a frame weight when the two coordinates of each
box have weights with the same sum. It is generic when the initial ideal of the cone for
this weight is stable under the frame torus. A chamber is a class of generic weights with
the same initial ideal. A Stanley expansion of a chamber writes the cycle of its initial
ideal as a sum of the coordinate subspaces of Stanley diagrams with nonnegative
multiplicities. The [Weyl symmetry group](#geometric-symmetries) acts on chambers and sends
a Stanley expansion of a chamber to a Stanley expansion of the transformed chamber. It sends
the diagrams of largest multiplicity to those of the transformed chamber. A chamber has an
attracting diagram when one diagram has strictly the largest multiplicity. A chamber with
tied maxima has none.

For C = 2 the cone is the cone over Gr(3,6). Its coordinates are the Plücker coordinates
$p_S$ for the 3-subsets $S$ of $`\{0,\dots,5\}`$, and the Plücker frame pairs $p_S$ with
$`p_{S^c}`$. The chambers of this frame are described through designs. A 2-(6,3,2) design is
a set of ten 3-subsets, one from each complementary pair, such that every pair of points lies
in exactly two of them. Six of the twelve designs have vectors $d_1,\dots,d_6$, equal to
$+1$ on the design and $-1$ off it, with sum zero. A frame weight $\omega$ has the six
coordinates $`x_i=\sum_S d_i(S)\,\omega_S`$, which sum to zero. When the largest $\lvert x_i\rvert$ is
attained at a single index $i$, let $\varepsilon$ be the sign of $x_i$. Let $\Gamma$ be the
graph on the other five indices in which $`\{a,b\}`$ is an edge when
$\varepsilon(x_a+x_b)>0$. Lean proves that $\Gamma$ has no two disjoint edges
([`c2NoDisjoint`](StanleyConj/S6StanleySums.lean)), so $\Gamma$ is a star with at most four
edges or a triangle.

The rest of the description was computed with the unpublished script
`positivity_chamber_fan_c2.py` (Mickler, `hidden_structure_2/code`) and is recorded in our
unpublished brief `stanley_sums_weyl_action_lean_brief.md` (9 December 2026, Part 2). The
script finds the chamber of a generic weight from a reduced Gröbner basis and crosses the
facets of the chambers until every facet leads to a type it has already found. A frame weight is generic exactly when no two of the $x_i$ sum to zero and the
largest $\lvert x_i\rvert$ is attained at a single index. Two generic weights lie in the same chamber
exactly when they have the same index $i$, sign $\varepsilon$ and graph $\Gamma$, which gives
912 chambers. When $\Gamma$ has $e$ edges, the Stanley expansion of the chamber has one
diagram of multiplicity $7-e$, ten of multiplicity 2 and $15+e$ of multiplicity 1. With no
edge this is the 26-term Petersen sum, and with one edge the 27-term sum. The Weyl symmetry
group has six orbits on the chambers, one for each isomorphism type of $\Gamma$: no edge, one
edge, a path with two edges, a triangle, a star with three edges and a star with four edges.
Lean states these computations as propositions (`C2Generic`, `C2Chambers`,
`C2StanleySums`, `C2OrbitSizes`) and does not prove them.

![The six types of chambers for C = 2, ordered by the number of edges of their graphs, with the walls between them](docs/chamber-types.svg)

The figure shows the graph $\Gamma$ of each type, with $e$ edges, and the number of chambers
of that type. A solid line joins two types whose chambers meet across a wall
$x_a+x_b=0$ with $a$ and $b$ different from $i$. Crossing such a wall adds or removes the
edge $`\{a,b\}`$ of $\Gamma$. A dashed line marks the walls
$\lvert x_i\rvert=\lvert x_j\rvert$, on which the index $i$ changes. The number at each end
of a line is the number of walls of one chamber of that type. For example, a chamber with no
edge has ten walls, each to a chamber with one edge, and a chamber with one edge has one wall
back. The counts are read from [`checks/chamber_fan_c2.json`](checks/chamber_fan_c2.json).

Each box of the cone is a pair $`\{S,S^c\}`$ of complementary 3-subsets. A **transversal**
chooses one subset from each of the ten pairs. The transversals are the Stanley diagrams of
the Plücker frame. Fix a chamber of
type $(i,\varepsilon,\Gamma)$. At $S$ the six design vectors split the indices into two
triples, and the triple that contains $i$, without $i$, labels the box by a pair
$`\{a,b\}`$ of the five other indices. An edge $`\{a,b\}`$ of $\Gamma$ is therefore a
box. Join two boxes when their labels are disjoint. The resulting graph is the Petersen
graph, and $\Gamma$ is a set of boxes no two of which are joined.

![Two copies of the Petersen graph on the ten boxes. In the second the box 24 is filled, its three edges are dashed and the triangle on its neighbours is thick.](docs/chamber-wall.svg)

Write $X$ for the transversal of largest multiplicity and $X_F$ for the transversal obtained
from $X$ by switching the boxes in $F$. In every chamber that the Weyl symmetry group reaches
from the six recorded representatives, with $e$ edges in its graph, the Stanley expansion is

```math
(7-e)\,X+2\sum_{v\notin\Gamma}X_{\{v\}}+\sum_{\{u,v\}\in E(P_\Gamma)}X_{\{u,v\}}+\sum_{g\in\Gamma}\bigl(2X_{N(g)}+X_{N(g)\cup\{g\}}\bigr).
```

Here $N(g)$ is the set of the three neighbours of $g$ in the Petersen graph, and $P_\Gamma$
is the graph obtained from the Petersen graph by replacing the three edges at each box $g$
of $\Gamma$ with the triangle on $N(g)$. The figure uses the representative with $i=3$, so
the labels are pairs from $`\{1,2,4,5,6\}`$. At left is the chamber with no edge: $X$ has
multiplicity 7, each box gives a single switch with multiplicity 2 and each edge a double
switch with multiplicity 1. At right is the neighbouring chamber across the wall of the box
24, which has the same $X$. Its expansion has $X$ with multiplicity 6, the triple switch of
15, 16 and 56 with multiplicity 2, and the switch of all four boxes with multiplicity 1. The
two expansions differ only at transversals that agree with $X$ outside 24, 15, 16 and 56.
This is the four-box formula that Lean proves
([`petersenWall_table_difference`](StanleyConj/S6StanleyChamberWall.lean)).
[`scripts/render_chamber_figures.py`](scripts/render_chamber_figures.py) checks the labels,
the walls and the counts against the recorded data before it draws the figures. It also
applies the 1440 elements of the Weyl symmetry group to the six representative weights and
checks the expansion above in the 912 different chambers that they reach. Lean proves that
the group transports Stanley expansions
([`Chamber.expansion_smul`](StanleyConj/GenStanleyChambers.lean)). That these are all the
chambers is the classification of the brief, which Lean does not prove. The
[note on these chambers](notes/geometric_symmetries/c2_chambers.md) records the rule and its
checks. The graph
$\Theta$ of [Mickler's 26-term Petersen sum](#micklers-26-term-petersen-sum) has Mickler's
flip labels as vertices, and each flip changes three cells. Lean matches the two tables of
26 terms after an explicit symmetry ([`S6DirectStanleySum.lean`](StanleyConj/S6DirectStanleySum.lean)).

| Result | Status |
|---|---|
| Action of the Weyl symmetry group on chambers, and equivariance of the diagrams of largest multiplicity | Proved in [`GenStanleyChambers.lean`](StanleyConj/GenStanleyChambers.lean). Uniqueness of Stanley expansions is proved. The existence of a Stanley expansion for arbitrary triples is a hypothesis in Lean. |
| Chamber-wall congruence | [`GenStanleyChamberWalls.lean`](StanleyConj/GenStanleyChamberWalls.lean) proves that two refinements of a common wall ideal have the same restricted `K`-polynomial. Their difference in the grading of the frame torus is divisible by `1 - e^χ` when restriction kills exactly the multiples of `χ`. The Weyl symmetry group transports the congruence by acting on both chambers and on the character. The identity for refinements of weights is proved in [`GenInitialRefinement.lean`](StanleyConj/GenInitialRefinement.lean). These results do not require a Stanley expansion or Claim K. |
| Jack evaluation in each chamber of a triple | Lean proves the evaluation, with a sign, from the existence of a Stanley expansion, its compatibility with the triple and the union theorem for Jack polynomials (`TripleFrame.evalJack_chamberClass`). The transport by the Weyl symmetry group needs neither these geometric hypotheses nor the hook choices of the diagrams. |
| ν = (2,1^k), λ/μ a vertical strip in four columns, C = 3 | An exact check computes three sample cycles of degree 287, with 151, 152 and 161 diagrams, each with a unique maximizer. |
| ν = (2,1^k), λ/μ a vertical strip in three columns, C = 2 | Lean verifies the attracting diagrams of the six tables of representatives recorded in the library. An exact check ([`checks/stanley_chambers.py`](checks/stanley_chambers.py)) matches all six cycles of initial ideals and verifies that their translates give 912 distinct sums. Lean does not prove that these are all the chambers. |
| [Petersen sum](#micklers-26-term-petersen-sum) and 27-term alternate | In [`S6DirectStanleySum.lean`](StanleyConj/S6DirectStanleySum.lean), the tables of multiplicities match the representatives of the chambers with no edge and with one edge, respectively, after explicit permutations. The theorems that realize these sums as chambers assume that the initial ideals are those computed. |
| Wall between the chamber with no edge and a chamber with one edge | [`S6StanleyChamberWall.lean`](StanleyConj/S6StanleyChamberWall.lean) verifies the primitive character of the wall, the signs of the two perturbations, the common attracting diagram, and the four-box formula for the difference of the 26- and 27-term tables. The application in Lean assumes that the wall ideal is homogeneous and the two identifications of initial ideals. The exact Sage check verifies those conditions for the Plücker model, the common facet and both cycles. It also verifies that the restricted `K`-polynomials are equal although the `K`-polynomials in the grading of the frame torus differ. |
| Mickler's seven-parameter window conjecture | [`S6MicklerWindows.lean`](StanleyConj/S6MicklerWindows.lean) states the conjecture with the marked cells and exterior hook factors of both families in the paper. Lean proves the all-zero case in the paper's coefficient convention and reduces the extra-row family to an explicit double Pieri identity. The general identities remain open in Lean. |
| ((3,2,1),(2,2);(4,3,2,1)) | Exact checks match the 250 cycles of the quadratic model recorded from a chamber walk and find two weights with tied maxima among 30 sampled generic weights. The chamber walk is not exhaustive. |

The exact checks are in [`checks/stanley_chambers.py`](checks/stanley_chambers.py). They include
a recomputation of the 27-term cycle in the coordinates of
[`S6DirectStanleySum.lean`](StanleyConj/S6DirectStanleySum.lean), but do not certify
completeness of a chamber fan. The optional `--kpoly` flag recomputes exponent support by
refining the weight
initial ideal to monomials and computing the multigraded numerator. This was rerun for the six
representatives for C = 2 recorded in the library and for the first recorded representative
of ((3,2,1),(2,2);(4,3,2,1)). The 250 support counts for that triple are from the separate
recorded computations, not a new full recomputation. In Lean, the remaining geometric
hypothesis for realizing the 27-term sum as a chamber, and for its cone-class formula, is that
the one-edge weight is generic and that its initial ideal has the 27-term Stanley expansion
(`OneEdgeExpansion`). The corresponding chamber statement for the Petersen sum assumes that
the initial ideal at the weight of the chamber with no edge is the one computed. With the
Jack link, the cone-class formula of the chamber with one edge gives a Jack formula in the
zeta characters, conditional on that hypothesis, for $\nu=(2,1^k)$ with $\lambda/\mu$ a
vertical strip in three columns. Independently, [`checks/mickler_windows.py`](checks/mickler_windows.py)
tests the 26-term window identity over the rational function field in the Jack parameter. It
reads the Lean definitions and checks 21 row-branch and 30 column-branch instances with gaps in
`{0,1}` and output size at most 9 against Sage's integral Jack basis.

## What remains open or unformalized

These conjectures are stated in Lean as propositions. The library proves the cases in the
last column.

| Conjecture | Lean proposition | Proved cases |
| --- | --- | --- |
| [Stanley, Conjecture 8.3](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=35), for all triples | [`stanley1989_conj_8_3_nonnegativity`](StanleyConj/Conjectures.lean#L75) | [`ν = (2, 1^k)`](#conjecture-83-for-ν--2-1k) |
| [Ben Dali and D'Adderio, §5.2.2, Conjecture 3](https://arxiv.org/html/2404.03904v2#S5.SS2) | [`bendali_daddario_2404_03904v2_conj_3_nonnegativity`](StanleyConj/Conjectures.lean#L126) | [`ν = (2, 1^k)`](#macdonald-nonnegativity-for-ν--2-1k) and [polynomiality over `ℚ`](#polynomiality-for-all-triples) |
| [Mickler, *The Stanley conjecture revisited*, v3, Conjecture 1.7](https://arxiv.org/abs/2401.01582v3), Jack case | [`mickler_2401_01582v3_conj_1_7_general_structure_jack`](StanleyConj/Conjectures.lean#L136) | [Conditional diagram expansions](#jack-stanley-sums) |
| [Mickler, *Hidden Structure*, v1, Conjecture 1.7, (11)](https://arxiv.org/pdf/2605.10608v1#page=4) | [`MacStanleySums.C2.MicklerPetersenWindowConjecture`](StanleyConj/S6MicklerWindows.lean#L138) | [The Petersen triple](#micklers-26-term-petersen-sum) |

* Statement (W) (`UnionCorr.StanleySmooth.StatementW`, from our unpublished positivity
  notes, 59.2) says that at a smooth point $I_T$ every Stanley diagram in a degeneration of
  the tangent cone has exactly $|\lambda|$ lower hooks. It remains an explicit hypothesis.
  Only an earlier route to Conjecture 8.5 uses it, and the proof of Conjecture 8.5 above does
  not.
* The degeneration hypothesis of the Stanley sum theorems
  (`UnionCorr.StanleySum.StanleyDegeneration`) says that the cone degenerates to Stanley
  diagrams. It remains an explicit hypothesis. Assuming it, Lean proves the expansion of
  *Revisited*, Conjecture 1.7, without its weight condition.
* The flow resolution conjecture
  ([`MacdonaldFlow.Cone.FlowResolutionConjecture`](StanleyConj/MacdonaldFlowCone.lean)) says
  that the union tangent cone has a free resolution whose generators are assigned to fibres
  of the lattice points of the flow polytope
  ([the flow polytope of a triple](#the-flow-polytope-of-a-triple)). Lean derives it from two
  explicit hypotheses, which have written arguments.
* Equivariant nonnegativity of the core
  ([`Geo.KWindowNonneg`](StanleyConj/GeoStatements.lean) for the family `ν = (2, 1^k)`) is
  proved for n = 2 and open for n ≥ 3. With it, Lean proves a hook expansion of the Macdonald
  coefficient at every L-shaped triple
  ([the equivariant Macdonald coefficient](#the-equivariant-macdonald-coefficient)). Lean proves
  the core formula, with a grading of the tangent cone of the core by the torus of $Y_n$ and
  the plane torus that it constructs (`UnionCorr.Zeta.coreEquivariantK`).
* Geometric KTT factorization ([`UnionCorr.KTT.KTTStatement`](StanleyConj/GenKTT.lean#L249),
  stated from our unpublished notes) and the Jack factorization conjecture (*Revisited*,
  Conjecture 4.4) remain open.
* The maximal-filling theorem of *Revisited* (Theorem 1.11, Stanley's Proposition 8.6) gives
  an explicit Stanley diagram when $c_{T}=1$ and each column of the unique
  Littlewood–Richardson tableau has the entries 1, 2, 3, … in order. It is stated but not
  fully formalized. The hook cancellation and the diagram weight are proved
  (`MaxFill.maxFill_cancellation`, `weight_maxFillDiagram`); the assembly with the Pieri
  rules and Jack limit remains.

## What is left as `sorry`

A theorem admitted with `sorry` has no Lean proof, and every result that uses it depends
on it. Every admitted theorem here is a published result. Its docstring gives the source,
the location and any change made in the Lean statement. Three of them combine a published
result with a translation of ours; they are marked below.

| Result | Admitted published results |
| --- | --- |
| Conjecture 8.3 for $\nu=(2,1^k)$ | none |
| Conjecture 8.5, the diagram $D_{T}$, and Ben Dali–D'Adderio for $\nu=(2,1^k)$ | Haiman, [arXiv:math/0010246v2](https://arxiv.org/abs/math/0010246v2), Theorems 1 and 2. Fulton, [arXiv:math/9908012v3](https://arxiv.org/abs/math/9908012v3), Theorems 11 and 12. Belkale, [arXiv:math/0511664v1](https://arxiv.org/abs/math/0511664v1), §3.5. Knutson, Tao and Woodward, [arXiv:math/0107011v2](https://arxiv.org/abs/math/0107011v2), §6.1 |
| The shifted Conjecture 4.1 | the five above; Molev, [arXiv:0704.0065v3](https://arxiv.org/abs/0704.0065v3), Theorem 2.1; Lassalle, [arXiv:math/0703487v2](https://arxiv.org/abs/math/0703487v2), §3 |
| Laurent integrality of shifted Jack coefficients, by interpolation | Lassalle, as above. Naqvi, Sahi and Sergel, [arXiv:2104.08598v1](https://arxiv.org/abs/2104.08598v1), Theorem C |
| Laurent integrality of shifted Jack coefficients, by characters, and the integer form of Alexandersson and Féray's Proposition 2 | Ben Dali, [arXiv:2402.14668v2](https://arxiv.org/abs/2402.14668v2), Corollary 3.6 |
| Gorensteinness of the union correspondence | Haiman, [arXiv:math/0010246v2](https://arxiv.org/pdf/math/0010246v2#page=19), Proposition 3.7.2, (38)–(39), p. 17, Proposition 3.7.3, pp. 17–18, proof of Proposition 3.7.4, (44)–(45), and Theorem 1, p. 19 |
| The geometric proof of Conjecture 8.3 for $\nu=(2,1^k)$ | Knutson and Miller, [arXiv:math/0110058v3](https://arxiv.org/abs/math/0110058v3), Theorems D and 1.7.1. With our translation: Gangopadhyay, Rasul and Sebastian, [arXiv:2209.09003v2](https://arxiv.org/abs/2209.09003v2), Theorem 3.8; Costello and Grojnowski, [arXiv:math/0310189v1](https://arxiv.org/abs/math/0310189v1), Theorem 6.1.2; Nakajima, [arXiv:1401.6782v1](https://arxiv.org/abs/1401.6782v1), Theorem 3.18 |
| None: stated in [`GenKTT.lean`](StanleyConj/GenKTT.lean#L196) and used in no proof | King, Tollu and Toumazet, J. Combin. Theory Ser. A 116 (2009), Theorem 1.4 |

Of the 16 declarations, 13 are external results and three include arguments from our notes.
These three are the theorem on [nested pairs in charts](StanleyConj/WGANested.lean) and the
[product of stratum classes and the Jack fixed-point formula](StanleyConj/UnionJackTheorem.lean).
The report classifies every admission. None is wholly our own.
CI publishes the generated `sorry-report/SORRIES.md` and
`sorry-report/sorries.json`, with the statements and sources, as the `sorry-report` artifact.

CI compares the dependencies of the main theorems with
[`scripts/highlights.expected`](scripts/highlights.expected) and publishes the report of
[`scripts/sorry_report.py`](scripts/sorry_report.py). The library declares no axioms. An
open claim is defined as a `Prop`, and a theorem that takes it as a hypothesis proves an
implication. In Lean, `#sorry_deps c` from [`tools/SorryDeps.lean`](tools/SorryDeps.lean)
lists the admitted declarations that `c` depends on.

## Papers

Since 2021 our work on Stanley's conjectures has moved from the spectral theory of Jack
functions and explicit hook products to windowing, symmetry and congruences. The papers
below appear in order of first arXiv posting.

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
`[Mickler, Unpublished notes 2026]`. They are not in this repository. This guide refers to five
of them by short names.

| Name in this guide | File and version |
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
