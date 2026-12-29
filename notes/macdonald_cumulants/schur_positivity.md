# Schur positivity of Macdonald cumulants

Dołęga conjectured that certain alternating sums of products of modified Macdonald functions, divided
by a power of $q-1$, have Schur coefficients in $ℕ[q,t]$. This note proves the conjecture by
constructing a bigraded representation of the symmetric group whose character is the given sum. The
representation is the last cohomology of a complex built from Haiman's isospectral Hilbert schemes.

**Status.**

- A proof of the conjecture appeared in the preprint *Schur positivity of LLT and Macdonald cumulants*,
  [Hexagon 2612.09825v1](https://hexagonmath.org/2612.09825v1), contributed by Axel Hu. The proof here
  uses the same complex with different modules.
  [Section 8](#8-relation-to-the-preprint-contributed-by-hu) compares the two.
- Sections 1–6 give a written proof, which uses two theorems of Haiman.
- Lean proves the conjecture for every number of partitions, assuming the same two theorems
  ([Section 7](#7-the-lean-proof)).

## 1. Statement and conventions

Let $\lambda^1,\ldots,\lambda^r$ be partitions with $r\ge 1$, and let $N$ be the sum of their sizes.
For a nonempty set $B$ of indices let $\lambda^B$ be the rowwise sum of the partitions
$\lambda^i$ with $i\in B$. Its row $k$ has length the sum of the lengths of row $k$ in these
partitions, and shorter partitions are padded with empty rows. Write $|\pi|$ for the number of blocks
of a set partition $\pi$ of $`\{1,\ldots,r\}`$, and $\widetilde H_\lambda[X;q,t]$ for the modified
Macdonald functions.

**Theorem.** There is a finite-dimensional representation $M$ of the symmetric group $S_{N}$, graded
by pairs of nonnegative integers, with

```math
\frac{1}{(q-1)^{r-1}}\sum_{\pi}(-1)^{|\pi|-1}(|\pi|-1)!
  \prod_{B\in\pi}\widetilde H_{\lambda^B}[X;q,t]=\mathrm{Frob}_{q,t}(M).
\qquad\text{(1)}
```

The sum is over all set partitions of $`\{1,\ldots,r\}`$, and the right side is the bigraded Frobenius
characteristic. In particular every Schur coefficient of the left side is a polynomial in $q$ and $t$
with nonnegative integer coefficients.

The left side is the Macdonald cumulant of Dołęga, *Macdonald cumulants, G-inversion polynomials and
G-parking functions*, [arXiv:1707.02656v2](https://arxiv.org/pdf/1707.02656v2#page=3), (2), p. 3 and
(4), p. 4. The last assertion is Conjecture 1.2 there, p. 4. For $r=1$ it is Haiman's theorem. Section
8.1, pp. 21–22, asks which geometric properties of isospectral Hilbert schemes would imply it.

The proof uses the following results of Haiman, *Hilbert schemes, polygraphs, and the Macdonald
positivity conjecture*, [arXiv:math/0010246v2](https://arxiv.org/pdf/math/0010246v2). The isospectral
Hilbert scheme $X_n$ parametrizes ideals of colength $n$ in $ℂ[x,y]$ together with an ordering of the
$n$ points of their support, with multiplicity (Definition 3.2.4, p. 9).

- **Lemma 3.3.1, pp. 9–10.** Over the open set where the first $k$ points are different from the last
  $n-k$, the scheme $X_n$ is isomorphic to the product $X_k\times X_{n-k}$.
- **Theorem 1, p. 19.** The scheme $X_n$ is Cohen–Macaulay. It is therefore flat of rank $n!$ over the
  Hilbert scheme.
- **Theorem 2, p. 23, with Proposition 3.7.3, p. 17, and (56), p. 22.** The Frobenius characteristic of
  the fibre of $X_n$ at the monomial ideal of $\lambda$ is $\widetilde H_\lambda[X;q,t]$.

We draw partitions with the longest row at the bottom and number rows and columns from zero. The box in
column $j$ and row $k$ gives the monomial $x^jy^k$, of weight $q^jt^k$. Our $x$ is Haiman's $y$, and
our $y$ is Haiman's $x$.

### Examples

For two partitions $\mu$ and $\nu$ the left side of (1) is

```math
\frac{\widetilde H_{\mu+\nu}-\widetilde H_\mu\,\widetilde H_\nu}{q-1}.
```

| Partitions | Value of (1) |
| --- | --- |
| $(1)$ and $(1)$ | $s_{11}$ |
| $(1,1)$ and $(1)$ | $s_{21}+ts_{111}$ |
| $(1)$, $(1)$ and $(1)$ | $s_{21}+(q+2)s_{111}$ |

The first row can be computed by hand. Here $\widetilde H_{(2)}=s_2+qs_{11}$ and
$\widetilde H_{(1)}^2=s_2+s_{11}$. The end of [Section 4](#4-the-complex) computes the representation.

## 2. Moving the input diagrams horizontally

Let the base be the polynomial ring

```math
S=ℂ[u_2,\ldots,u_r],\qquad u_1=0,\qquad \deg u_i=(1,0).
```

We call $u_i$ the shift of the input $\lambda^i$. For a nonempty set $B$ of inputs put
$n_{B}=|\lambda^B|$ and define an ideal of $S[x,y]$ by

```math
f_{B,k}(x)=\prod_{i\in B}(x-u_i)^{\lambda^i_k},\qquad
I_{B}=\big(\,y^kf_{B,k}(x)\;:\;k\ge 0\,\big),
\qquad\text{(2)}
```

where $\lambda^i_k$ is the length of row $k$ of $\lambda^i$. The polynomials $f_{B,k}$ are monic in
$x$, and each divides the preceding one. As an $S$-module, the quotient $S[x,y]/I_{B}$ is therefore the
direct sum of the free modules $y^kS[x]/(f_{B,k})$, and it has rank $n_{B}$. At the origin of the
base, where all shifts are zero, $I_{B}$ is the monomial ideal of $\lambda^B$.

Suppose that $B$ is divided into groups and that the shifts of inputs in different groups are
different. By the Chinese remainder theorem in each row, the map from $S[x,y]/I_{B}$ to the product of
the quotients for the groups is then an isomorphism. It is a map of algebras, since it is induced by
inclusions of ideals. Shifts in the same group may coincide.

For a set $L$ of $n_{B}$ labels, let $P(B,L)$ be the algebra of the pullback of the isospectral
Hilbert scheme along the family $I_{B}$, with its points labelled by $L$. It is generated over $S$ by the
coordinates $x_l,y_l$ with $l\in L$, and it is free over $S$ of rank $n_{B}!$ by Theorem 1. If the
inputs in $B$ are empty, put $P(B,\varnothing)=S$. We use the full pullback, which can have nilpotent
elements where shifts coincide.

## 3. An algebra for each set partition

Fix the label set $`\{1,\ldots,N\}`$. An allocation for a set partition $\pi$ divides the labels into
sets $L_{B}$ with $|L_{B}|=n_{B}$, one for each block. Put

```math
A_\pi=\bigoplus_{(L_{B})}\;\bigotimes_{B\in\pi}P(B,L_{B}),
\qquad\text{(3)}
```

where the sum is over all allocations and the tensor product is over $S$. The symmetric group $S_{N}$
permutes the labels. The number of allocations is the multinomial coefficient
$`N!/\prod_{B}n_{B}!`$, so $A_\pi$ is free of rank $N!$ over $S$ for every $\pi$.

**The refinement maps.** Let $\tau$ refine $\pi$. Merging blocks turns an allocation for $\tau$ into
one for $\pi$. Define $A_\pi\to A_\tau$ by sending, for each allocation for $\tau$, every coordinate of
the merged allocation to the same coordinate. We show that this respects the relations. Where the
shifts are pairwise different, Section 2 splits the family $I_{B}$ into the families of its inputs, and
Lemma 3.3.1, applied repeatedly, writes the ordered cover as a disjoint union over the ways to
distribute the labels among the inputs. There the map is the restriction to some of these components.
So every relation of $A_\pi$ maps to an element of $A_\tau$ that is zero on a dense open subset of the
base. Such an element is zero, because $A_\tau$ is free over $S$. The maps are homogeneous, commute
with $S_{N}$, and compose strictly, since they are determined by the coordinates.

**Local isomorphisms.** Suppose that at a point of the base any two inputs in the same block of $\pi$
but in different blocks of $\tau$ have different shifts. Then $A_\pi\to A_\tau$ is an isomorphism near
that point. This follows from the same decomposition, now applied only to the division of each block of
$\pi$ into blocks of $\tau$. Inputs in one block of $\tau$ may have equal shifts, and the algebras may
have nilpotent elements.

**The character.** The fibre of $A_\pi$ at the origin is a sum over allocations of tensor products of
the fibres in Theorem 2. Its Frobenius characteristic is the product of the functions
$\widetilde H_{\lambda^B}$. The shifts form a regular sequence of $r-1$ elements of weight $q$, so

```math
\mathrm{Frob}_{q,t}(A_\pi)=\frac{1}{(1-q)^{r-1}}\prod_{B\in\pi}\widetilde H_{\lambda^B}[X;q,t].
\qquad\text{(4)}
```

All degrees are nonnegative, since the generators $x_l$, $y_l$ and $u_i$ have nonnegative degrees.

## 4. The complex

Order the set partitions by refinement, starting with the partition $0$ into one block. Put $d=r-1$ and

```math
C^k=\bigoplus_{0=\pi_0 < \pi_1 < \cdots < \pi_k}A_{\pi_k},\qquad 0\le k\le d.
\qquad\text{(5)}
```

The differential of a cochain $c$ has on the chain $0 < \pi_1 < \cdots < \pi_{k+1}$ the value

```math
\sum_{i=1}^{k}(-1)^{i-1}c(0,\pi_1,\ldots,\widehat{\pi_i},\ldots,\pi_{k+1})
+(-1)^k\,\rho\big(c(0,\pi_1,\ldots,\pi_k)\big),
\qquad\text{(6)}
```

where $\rho$ is the refinement map from $A_{\pi_k}$ to $A_{\pi_{k+1}}$. In degree zero the
differential is the refinement map to every other partition. Its square is zero because the refinement
maps compose strictly.

**The complex is exact away from the origin.** Localize at a prime of $S$ that does not contain all the
shifts. Let $\theta$ be the partition that puts two inputs in one block when their shifts agree modulo
the prime. It has at least two blocks, because $u_1=0$. For a partition $\pi$ let $f(\pi)$ be the common
refinement of $\pi$ and $\theta$. Then $f$ preserves the order, $\pi\le f(\pi)$, and
$f(0)=\theta\ne 0$. By Section 3 the map $`r_\pi:A_\pi\to A_{f(\pi)}`$ is an isomorphism after
localization.

It is convenient to extend a cochain to all weakly increasing sequences of partitions, by zero on
sequences with a repetition and on sequences that do not start at $0$. Define

```math
(hc)(\pi_0,\ldots,\pi_{k-1})=r_{\pi_{k-1}}^{-1}\sum_{i=0}^{k-1}(-1)^i\,
c\big(\pi_0,\ldots,\pi_i,f(\pi_i),\ldots,f(\pi_{k-1})\big).
```

This is again zero on sequences with a repetition and on those that do not start at $0$. Let $D$ be the
differential that deletes every entry of a sequence, including $\pi_0$, so that $D$ is the negative of
(6). The usual computation for a prism gives

```math
(Dh+hD)\,c(\pi_0,\ldots,\pi_k)=r_{\pi_k}^{-1}\,c\big(f(\pi_0),\ldots,f(\pi_k)\big)-c(\pi_0,\ldots,\pi_k).
```

The first term on the right is zero, because $f(\pi_0)\ne 0$ for every $\pi_0$. So $h$ contracts the
localized complex.

**Example.** Take two single boxes and write $u=u_2$. The base is $ℂ[u]$. The algebra $A_0$ is
$ℂ[u,x_1]/(x_1(x_1-u))$, with $x_2=u-x_1$ and $y_1=y_2=0$. The other algebra is $ℂ[u]\oplus ℂ[u]$, with
one summand for each of the two allocations. The refinement map sends $1$ to $(1,1)$ and $x_1$ to
$(0,u)$. It is an isomorphism where $u\ne 0$. Its cokernel is $ℂ[u]/(u)$, of degree zero, and the
transposition acts on it by $-1$. This is the value $s_{11}$ in the table.

## 5. Exactness below the last degree

The modules $C^k$ are finite and free over $S$. By Section 4 the cohomology is supported at the origin,
so it has finite length. We show that $H^i(C)=0$ for $i < d$.

For $d=0$ there is nothing to prove. Otherwise localize at the origin, where $S$ becomes a regular
local ring of dimension $d$. Let $Q^0=C^0$, and let $Q^i$ be the quotient of $C^i$ by the image of
$C^{i-1}$. We prove by induction that $Q^i$ has depth at least $d-i$. The module $Q^0$ is free, so this
holds for $i=0$. Suppose that it holds for some $i < d$. The kernel of $Q^i\to C^{i+1}$ is $H^i(C)$, a
submodule of finite length. A module of positive depth has no nonzero submodule of finite length, so
$H^i(C)=0$. The sequence

```math
0\to Q^i\to C^{i+1}\to Q^{i+1}\to 0
```

is then exact, and the depth lemma gives depth at least $d-i-1$ for $Q^{i+1}$.

Hence $M=H^d(C)$ is finite-dimensional, and $C$ is a free resolution of $M$ over $S$.

## 6. The character of the last cohomology

Let $\pi$ have $k$ blocks. In the Euler characteristic of $C$ the algebra $A_\pi$ occurs with
multiplicity the sum of $(-1)^j$ over all chains with $j$ steps from $0$ to $\pi$. This is the Möbius
number of the interval from $0$ to $\pi$, the lattice of set partitions of the $k$ blocks. It equals

```math
(-1)^{k-1}(k-1)!.
```

To see this, note that for $\pi\ne 0$ the sum of the Möbius numbers of all partitions from $0$ to $\pi$
is zero, and that this determines them. The stated values satisfy these equations by the identity of
exponential generating functions

```math
\sum_{j\ge 1}(-1)^{j-1}(j-1)!\,\frac{(e^z-1)^j}{j!}=\log(e^z)=z.
```

By Section 5 the Euler characteristic of $C$ is $(-1)^d$ times the characteristic of $M$. With (4) this
gives

```math
\mathrm{Frob}_{q,t}(M)=\frac{(-1)^d}{(1-q)^d}\sum_\pi(-1)^{|\pi|-1}(|\pi|-1)!
\prod_{B\in\pi}\widetilde H_{\lambda^B}[X;q,t],
```

which is (1). The degrees of $M$ are nonnegative, since $M$ is a quotient of $C^d$.

## 7. The Lean proof

The conjecture is the proposition
[`Dolega.dolega_1707_02656v2_conj_1_2_macdonald_positivity`](../../StanleyConj/DolegaPositivity.lean).
Lean proves it for every number of partitions and all shapes
([`DolegaEndpointsFinal.lean`](../../StanleyConj/DolegaEndpointsFinal.lean)):

```lean
theorem Dolega.dolega_1707_02656v2_conj_1_2_macdonald_positivity_holds :
    dolega_1707_02656v2_conj_1_2_macdonald_positivity
```

The theorem depends on two results of Haiman that the library admits with `sorry`,
`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` (Theorem 1) and
`UnionCorr.haiman2001_theorem_2_monomial_fibre` (Theorem 2). It adds no admitted result to the library.

The proof first deduces the conjecture from two statements about the algebras (3), which are defined in
[`DolegaGeometric.lean`](../../StanleyConj/DolegaGeometric.lean).

**The decomposition over different shifts**, `Dolega.Moving.DisjointComparisonAll`. Over pairwise
different shifts, every prime of the ordered cover for an allocation lies on the component of some
distribution of the labels among the inputs. At every prime of such a component, the ideals of the cover
and of the component are equal in the local ring. The proof uses no admitted result. At a given prime,
choose for each label an input whose plane scheme contains its point. Haiman's Lemma 3.3.1, applied to
one input at a time, splits the equations of each block into the equations of its inputs. The degree of
a characteristic polynomial then shows that every input receives as many labels as it has boxes.

**The bigraded characters**, `Dolega.Moving.EndpointGradings`, the graded form of (4). It asks for the
bigraded representations of $S_{N}$ on the fibres at the origin, and for projections of the algebras
$A_\pi$ onto the multiplicity spaces of each Schur function in each bidegree. The projections must commute
with the refinement maps, and the multiplicity spaces must have the Hilbert series that (4) predicts. The
proof has three parts.

- The scaling by $(q,t)$ acts on the ordered cover of each input, hence on every $A_\pi$. For one
  embedding of $ℚ(q,t)$ in $ℂ$, its eigenspaces are the bigraded pieces.
- The trace of the scaling and a permutation on the fibre at the origin is a sum over the allocations
  that the permutation fixes. Each contributes the product of the characters of Haiman's fibres.
- Every Schur function is the character of a representation generated by one vector. The Jacobi–Trudi
  determinant writes it as a difference of characters of permutation representations, and its Hall
  product with itself is one. An element of the group algebra then projects every representation onto
  the multiplicity space.

| Step | Lean declaration |
| --- | --- |
| The ideals (2) form a free family of rank $n_{B}$ | [`Dolega.Rows.finite_free_flat`, `finrank_planeQuotient`](../../StanleyConj/DolegaRowsBasis.lean) |
| Splitting (2) for groups with different shifts | [`Dolega.Rows.localizedCRT`](../../StanleyConj/DolegaRowsCRT.lean) |
| The algebras (3) are finite and flat | [`Dolega.Refinement.chartProduct_finite_flat`](../../StanleyConj/DolegaRefinementHaiman.lean) |
| The decomposition over different shifts | [`Dolega.Moving.disjointComparisonAll_holds`](../../StanleyConj/DolegaComparison.lean) |
| The scaling and the permutations act on all algebras (3) | [`Dolega.Moving.endpointActions`](../../StanleyConj/DolegaEndpoints.lean), [`Dolega.Moving.referenceScaling_nonempty`](../../StanleyConj/DolegaEndpointsRows.lean) |
| The Hilbert series of a flat family over the shifts | [`Dolega.Endpoints.Horizontal.hasNumerator`](../../StanleyConj/DolegaEndpointsHilbert.lean) |
| The traces on the fibres at the origin | [`Dolega.Moving.originComparison_holds`](../../StanleyConj/DolegaEndpointsComparison.lean) |
| The representations for the Schur functions | [`Dolega.Moving.schurGenerators_holds`](../../StanleyConj/DolegaEndpointsSchur.lean) |
| The graded form of (4) | [`Dolega.Moving.endpointGradings_holds`](../../StanleyConj/DolegaEndpointsFinal.lean) |
| The refinement maps compose strictly | [`Dolega.Refinement.refinement_comp`](../../StanleyConj/DolegaRefinement.lean) |
| The local isomorphisms of Section 3 | [`Dolega.Refinement.chartRefinement_localized_bijective`](../../StanleyConj/DolegaRefinementHaiman.lean) |
| The Frobenius characteristic of these traces | [`Dolega.frobenius_allocationTrace`](../../StanleyConj/DolegaAllocations.lean) |
| The contraction of Section 4 | [`Dolega.Complex.Cut.prism`](../../StanleyConj/DolegaComplex.lean), [`Dolega.Exact.contractsOffOrigin_of_localizedCuts`](../../StanleyConj/DolegaExactDiagram.lean) |
| Exactness and finiteness of $M$ | [`Dolega.Exact.partition_exact_and_finite_top_of_separation`](../../StanleyConj/DolegaExactDiagram.lean) |
| The alternating count of chains | [`Dolega.alternating_chain_count`](../../StanleyConj/DolegaMobius.lean) |
| The Schur coefficient as a count of dimensions | [`Dolega.kostka_eq_top`](../../StanleyConj/DolegaPositivity.lean) |

The Lean proof differs from the written one in two places. In Lean the partition with one block is the
greatest element, since Mathlib orders partitions with the finer ones below. The exactness proof in
[`DolegaExact.lean`](../../StanleyConj/DolegaExact.lean) reduces modulo one shift at a time and does not
use depth.

## 8. Relation to the preprint contributed by Hu

The preprint [Hexagon 2612.09825v1](https://hexagonmath.org/2612.09825v1), dated 28 December 2026,
states (1) as Theorem 1.1, [p. 2](https://hexagonmath.org/pdf/2612.09825v1#page=2). Its proof of the
Macdonald case goes through cumulants of LLT polynomials, and it also proves the conjecture of Dołęga and
Kowalski on those. The complex (5) and its exactness criterion are in Section 7 of the preprint, (7.1)
and Theorem 7.1, [pp. 10–12](https://hexagonmath.org/pdf/2612.09825v1#page=10). We use the
same complex, with the chains read in the opposite order and with the first shift fixed instead of the
last.

The modules are different. Here they are the coordinate rings of Haiman's ordered covers over a
family of moving diagrams, and the maps between them are restrictions. So the representation $M$ is also
a module over the ring of all labelled coordinates. We make no claim of priority for the conjecture or for
the complex.

The preprint is accompanied by a
[Lean project](https://github.com/AxelHu/lean-formalizations/tree/c4ea3fdee9a8db274204f464dbc490c616989dc1/llt-cumulants).
Its description says that it proves the divisibility and the nonnegativity without further hypotheses,
for the polynomials defined by the formula of Haglund, Haiman and Loehr. According to Section 12.5 of the
preprint, the identification of these with the classical Macdonald functions is outside that
formalization. The library here uses the functions characterized by orthogonality and triangularity. We
have read the description of the project and have not built it.

## 9. What the theorem does not give

The theorem concerns Schur coefficients of cumulants. Ben Dali and D'Adderio's
[Conjecture 3](../../HIGHLIGHTS.md#the-conjectures) concerns the coefficients of products in the basis of
Macdonald polynomials. The theorem does not imply it.

## 10. Checks

[`check_cumulants.py`](check_cumulants.py) computes the left side of (1) exactly for all 33 families of
at least two nonempty partitions with total size at most five. All 163 nonzero Schur coefficients
lie in $ℕ[q,t]$. It also checks the three examples in Section 1. It uses the modified Macdonald
functions of Sage and does not depend on the proof. It was run on 28 December 2026 with

```sh
sage -python -B notes/macdonald_cumulants/check_cumulants.py
```
