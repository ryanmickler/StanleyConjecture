# Hives and puzzles

A Littlewood–Richardson coefficient counts the integer hives with a given boundary. Lean proves four
published theorems on these coefficients from this count. None of the proofs uses an admitted result.

| Theorem | Published source | Lean |
| --- | --- | --- |
| The Horn criterion for positivity | Fulton, Theorems 11 and 12 | [`fulton2000_thm_11_12_horn`](../../StanleyConj/SmoothHornSupport.lean) |
| Saturation | Knutson and Tao, in the form of Buch | [`Hive.lrCoeff_pos_of_stretch_pos`](../../StanleyConj/HiveSaturation.lean) |
| Stretching preserves multiplicity one | Knutson, Tao and Woodward, §6.1 | [`knutson_tao_woodward2004_sec_6_1_stretch`](../../StanleyConj/SmoothHornDilation.lean) |
| Factorization at an essential Horn equality | King, Tollu and Toumazet, Theorem 1.4 | [`king_tollu_toumazet2009_thm_1_4_lr_factorization_essential_horn`](../../StanleyConj/GenKTT.lean) |

The proof of [Stanley's Conjecture 8.5](../stanley_8_5/smoothness_and_8_5.md) uses the first and the
third theorem. [Geometric KTT](../geometric_ktt/geometric_ktt.md) uses these two and the fourth.

This note gives the definitions, the four statements, and the proofs of the last two theorems. The
proofs of the first two are in separate notes on [saturation](incidence.md) and on
[the Horn criterion](horn.md).

## 1. Hives

Let $n\ge 0$. The grid of size $n$ consists of the points $(j,i)$ with $0\le j\le i\le n$. Two points
are neighbours when they differ by $(0,1)$, $(1,1)$ or $(1,0)$, up to sign. Two unit triangles with a
common side form a unit rhombus. The **slack** of a function $h$ on a rhombus is the sum of its values
at the two ends of the common side minus the sum of its values at the other two corners.

A **hive** is a function with nonnegative slack on every unit rhombus of the grid. Three partitions
$\mu$, $\nu$, $\lambda$ of length at most $n$ prescribe its values on the boundary, starting from
$h(0,0)=0$:

* the increments along the left side $(0,0),\ldots,(0,n)$ are the parts of $\nu$;
* the increments along the diagonal $(0,0),\ldots,(n,n)$ are the parts of $\lambda$;
* the increments along the bottom $(0,n),\ldots,(n,n)$ are the parts of $\mu$.

A hive with this boundary exists only if $|\lambda|=|\mu|+|\nu|$.

**Theorem 1** ([`Hive.lrCoeff_eq_card_intHive`](../../StanleyConj/HiveLR.lean)). If $\mu$, $\nu$ and
$\lambda$ have length at most $n$, then $c^\lambda_{\mu\nu}$ is the number of hives with integer values
and this boundary.

The proof takes sums of the entries of Littlewood–Richardson arrays, which are counted by the
coefficient in the library of Axiom Math.

## 2. Puzzles

Let $I$, $J$ and $K$ be subsets of $0,\ldots,n-1$. A **puzzle** of Knutson, Tao and Woodward labels
every edge of the grid by 0, 1 or 10, so that the three labels of each unit triangle are all 0, all 1,
or 0, 1, 10 in the cyclic order fixed by the orientation. The edges with label 1 are at the positions
in $I$ on the bottom, in $J$ on the left side, and in $K$ on the diagonal. The remaining boundary edges
have label 0. An edge with label 10 is the common side of two triangles, which form a rhombus of the
puzzle.

**The slack identity** ([`Hive.puzzle_horn_slack_eq`](../../StanleyConj/HivePuzzleDefs.lean)). For
every puzzle and every function $h$ with boundary $\mu$, $\nu$, $\lambda$,

$$ \sum_{i\in I}\mu_i+\sum_{j\in J}\nu_j-\sum_{k\in K}\lambda_k=\sum_{R}\text{slack}_R(h), $$

where $R$ runs over the rhombi of the puzzle. The parts are numbered from 0. For a hive the right side
is nonnegative. If the left side is zero, then $h$ has slack zero on every rhombus of the puzzle.

Let $I$ have $r$ elements $i_0 < \cdots < i_{r-1}$. Its partition $\pi(I)$ has the parts $i_a-a$.

**Theorem 2** (Knutson, Tao and Woodward, Theorem 1;
[`Hive.lrCoeff_hornPart_eq_card_puzzle`](../../StanleyConj/HivePuzzleBijection.lean)). If $I$, $J$ and
$K$ have the same number of elements, the number of puzzles is the Littlewood–Richardson coefficient of
$\pi(I)$, $\pi(J)$ and $\pi(K)$, with $\pi(K)$ as the output.

The Lean proof is algebraic. Let $m=n-r$. Contracting the all-0 triangles of a puzzle $P$ to points and
its rhombi to segments gives a map $p_1$ from the grid of size $n$ to the grid of size $r$. Contracting
the all-1 triangles instead gives a map $p_0$ to the grid of size $m$, and $p_0(v)+p_1(v)=v$. Put

$$ L((a,b),(x,y))=ax+(b-a)y. $$

A **convex hive** is a function whose negative is a hive. The puzzle determines a convex hive $g$ on
the grid of size $r$ such that $p_1(v)$ minimizes $q\mapsto g(q)-L(p_0(v),q)$ for every $v$. Conversely,
the minimizers for a convex hive $g$ define the maps $p_1$ and $p_0$, and the puzzle is read off from
them. Reversing the grid turns convex hives into hives, and Theorem 1 counts them.

Theorem 2 and the slack identity prove one direction of the Horn criterion
([`Hive.horn_inequality_of_lrCoeff_pos`](../../StanleyConj/HivePuzzleBijection.lean)).

## 3. The four theorems

All partitions have length at most $n$, and rows are numbered from 0. Write $c(I,J,K)$ for the
coefficient in Theorem 2, and $p\mu$ for the partition with the parts $p\mu_i$. Let $\mu_I$ consist of
the parts of $\mu$ in the rows $I$, and let $I'$ be the complement of $I$ in $0,\ldots,n-1$.

**The Horn criterion.** Let $n\ge 1$ and $|\lambda|=|\mu|+|\nu|$. Then $c^\lambda_{\mu\nu}>0$ if and only
if the inequality

$$ \sum_{k\in K}\lambda_k\le\sum_{i\in I}\mu_i+\sum_{j\in J}\nu_j $$

holds for all subsets $I$, $J$, $K$ of the same size $r$ with $0 < r < n$ and $c(I,J,K)>0$.

**Saturation.** Let $p\ge 1$. If the coefficient of $p\mu$, $p\nu$, $p\lambda$ is positive, then
$c^\lambda_{\mu\nu}>0$. Lean proves this from the statement that a rational hive with boundary $\mu$,
$\nu$, $\lambda$ can be replaced by an integer hive with the same boundary
([`Hive.nonempty_intHive_of_ratHive`](../../StanleyConj/HiveSaturation.lean)).

**Stretching at multiplicity one** (Fulton's conjecture). Let $p\ge 1$. If $c^\lambda_{\mu\nu}=1$, then
the coefficient of $p\mu$, $p\nu$, $p\lambda$ is 1.

**Factorization.** Let $c^\lambda_{\mu\nu}>0$ and $c(I,J,K)=1$, and suppose that the Horn inequality for
$I$, $J$, $K$ is an equality. Then

$$ c^\lambda_{\mu\nu}=c^{\lambda_K}_{\mu_I\nu_J}\cdot c^{\lambda_{K'}}_{\mu_{I'}\nu_{J'}}. $$

A triple $I$, $J$, $K$ with $c(I,J,K)=1$ is called **essential**. By Theorem 2 it has exactly one puzzle.

## 4. Puzzles with one filling

A puzzle is **rigid** if no other puzzle has the same boundary. Knutson, Tao and Woodward characterize
these puzzles by paths. The all-0 triangles, the all-1 triangles and the rhombi divide a puzzle into
regions. Orient each edge between two regions of different types by the rule of their §4.1. A
**gentle path** follows these oriented edges and turns by at most 60° at each vertex. A
**gentle loop** is a closed gentle path.

**Theorem 3** (Knutson, Tao and Woodward, Theorems 6 and 7;
[`Hive.Puzzle.isRigid_iff_no_gentle_loop`](../../StanleyConj/HiveFulton.lean)). If $I$, $J$ and $K$
have the same number of elements, a puzzle is rigid if and only if it has no gentle loop.

*No gentle loop implies rigid.* Let $P$ be a puzzle with no gentle loop. For each oriented edge count
the gentle paths that start there and end at the boundary. The counts are finite and positive. They are
the slacks at the oriented edges of a function whose other slacks are zero. Add to a large multiple of
this function the sum of the quadratic hive of slack one at $p_1(v)$ and at $p_0(v)$. The result is an
integer hive whose slack is zero on the rhombi of $P$ and positive on every other unit rhombus. By the
slack identity the left side for $I$, $J$, $K$ is zero, so the hive also has slack zero on the rhombi of
any other puzzle $Q$ with the same boundary. Every rhombus of $Q$ is then a rhombus of $P$. Both puzzles
have $r(n-r)$ rhombi, so they have the same rhombi, and these determine the puzzle. The paper
constructs a honeycomb from the same counts.

*A gentle loop implies not rigid.* Take a gentle loop of least length. It passes through each vertex at
most once, and two of its vertices are neighbours in the grid only if they are consecutive in the loop.
The proof uses a finite check on the 29 possible configurations of labels around an interior vertex.
Changing the labels of the edges at the loop then gives a second puzzle with the same boundary. Knutson,
Tao and Woodward call this **breathing**.

## 5. Stretching preserves multiplicity one

Let $c^\lambda_{\mu\nu}=1$ and $p\ge 1$. For $r$ at least the three lengths, choose $m$ and subsets $I$,
$J$, $K$ of $0,\ldots,r+m-1$ with $\pi(I)=\mu$, $\pi(J)=\nu$ and $\pi(K)=\lambda$. By Theorem 2 there is
one puzzle with this boundary, and by Theorem 3 it has no gentle loop. Let $g$ be its convex hive.

The function $pg$ is the convex hive of a puzzle for $p\mu$, $p\nu$, $p\lambda$, of size $r+pm$. Its
vertices are written $q+s$, with $q$ in the grid of size $r$ and $s$ in the grid of size $pm$. If $p$
divides $s$, the labels around the vertex $q+s$ are those around $q+s/p$ in the first puzzle. At every
other vertex, an oriented edge can only continue in a straight line. A gentle loop of the second puzzle
would therefore give one of the first
([`Hive.no_gentle_loop_scale`](../../StanleyConj/HiveFulton.lean)). There is none, so the second puzzle
is rigid. By Theorem 2 the coefficient of $p\mu$, $p\nu$, $p\lambda$ is 1.

This follows §§5–6.1 of Knutson, Tao and Woodward, with their inflation of puzzles expressed by scaling
convex hives.

## 6. The factorization of King, Tollu and Toumazet

Let $I$, $J$, $K$ be an essential triple of size $r$ and let $n=r+m$. Let $P$ be its puzzle, with the
maps $p_1$ and $p_0$ of §2. It has no gentle loop. Suppose that the inequality for $I$, $J$, $K$ is an
equality for $\mu$, $\nu$, $\lambda$. The formula

$$ h(v)=h_1(p_1(v))+h_0(p_0(v)) $$

defines a bijection from pairs $(h_1,h_0)$ to integer hives $h$ with boundary $\mu$, $\nu$, $\lambda$.
Here $h_1$ runs over the integer hives of size $r$ with boundary $\mu_I$, $\nu_J$, $\lambda_K$, and
$h_0$ over those of size $m$ for the complementary rows
([`Hive.intHiveEquivProdOfEssentialHorn`](../../StanleyConj/HiveKTT.lean)). Theorem 1 then gives the
product of coefficients.

*The sum is a hive.* On a rhombus whose two triangles lie in the same region, the slack of $h$ is
nonnegative because $h_1$ and $h_0$ are hives. Otherwise the common side is one of the oriented edges.
At an interior vertex, the slack at an incoming oriented edge is the sum of the slacks at the outgoing
edges that continue it gently, or it is one of them plus a slack of $h_1$ or $h_0$. Lean checks this on the 29 configurations.
There are no gentle loops, so repeating the step reaches the boundary, where the slacks are nonnegative
because $\mu$, $\nu$ and $\lambda$ are partitions.

*Every hive is such a sum.* Let $h$ be a hive with boundary $\mu$, $\nu$, $\lambda$. The inequality is an
equality, so $h$ has slack zero on every rhombus of $P$. This determines $h_1$ and $h_0$ with
$h_1(0,0)=h_0(0,0)=0$. A slack of $h_1$ or $h_0$ is a sum of slacks of $h$ along a strip of rhombi, so
both are hives.

Roth (*Reduction rules for Littlewood–Richardson coefficients*,
[arXiv:1004.5133v1](https://arxiv.org/abs/1004.5133v1), §1) says that King, Tollu and Toumazet also use
puzzles, and that Derksen and Weyman prove the theorem independently with quivers. We have not compared
this proof with theirs.

## 7. The Lean files

| Files in `StanleyConj` | Content |
| --- | --- |
| [`TriGridDefs`](../../StanleyConj/TriGridDefs.lean) | The grid, rhombi, slacks and hives |
| [`HiveLR`](../../StanleyConj/HiveLR.lean) | The boundary, Theorem 1, sums and multiples of hives |
| [`HivePuzzleDefs`](../../StanleyConj/HivePuzzleDefs.lean) | Puzzles, the slack identity, the partition of a subset |
| [`HivePuzzleBijection`](../../StanleyConj/HivePuzzleBijection.lean) | Theorem 2 and the necessity of the Horn inequalities |
| [`HiveRigidity`](../../StanleyConj/HiveRigidity.lean) | Gentle loops, and rigidity when there are none |
| [`HiveFulton`](../../StanleyConj/HiveFulton.lean) | Breathing, scaling, and stretching at multiplicity one |
| [`HiveKTT`](../../StanleyConj/HiveKTT.lean) | The bijection of §6 |
| [`HiveFarkas`](../../StanleyConj/HiveFarkas.lean), [`HiveFlatspaces`](../../StanleyConj/HiveFlatspaces.lean), [`HiveBuchProp1`](../../StanleyConj/HiveBuchProp1.lean) | Linear inequalities over the rationals, and Buch's Proposition 1 |
| [`HiveGrid`](../../StanleyConj/HiveGrid.lean), [`HiveGridIncidence`](../../StanleyConj/HiveGridIncidence.lean), [`HiveGridRestore`](../../StanleyConj/HiveGridRestore.lean), [`HiveIncidence`](../../StanleyConj/HiveIncidence.lean), [`HiveCorner`](../../StanleyConj/HiveCorner.lean), [`HiveSaturation`](../../StanleyConj/HiveSaturation.lean) | [Saturation](incidence.md) |
| [`HiveCut`](../../StanleyConj/HiveCut.lean), [`HiveCutPuzzle`](../../StanleyConj/HiveCutPuzzle.lean), [`HiveFeasibility`](../../StanleyConj/HiveFeasibility.lean), [`HiveHorn`](../../StanleyConj/HiveHorn.lean), [`HiveHornIndex`](../../StanleyConj/HiveHornIndex.lean) | [The Horn criterion](horn.md) |

The definitions in `TriGridDefs` are adapted from the triangular grid files of
[PerAlexandersson/AFPublic](https://github.com/PerAlexandersson/AFPublic) at commit `800f2b8c`, under
the Apache 2.0 license. That library uses a newer version of Lean, so this one cannot import it at
present. The file keeps its names, so that an import can replace the copied definitions later.

To check that a theorem uses no admitted result, add lines such as these to a copy of
[`tools/SorryDeps.lean`](../../tools/SorryDeps.lean), and run the copy with `lake env lean` from the root
of the repository.

```lean
#sorry_deps UnionCorr.KTT.king_tollu_toumazet2009_thm_1_4_lr_factorization_essential_horn
#print axioms Hive.lrCoeff_stretch_eq_one
```

The dependency snapshot [`scripts/highlights.expected`](../../scripts/highlights.expected) records the
same facts, and CI compares it with the compiled library.

## Sources

* Anders Skovsted Buch, *The saturation conjecture (after A. Knutson and T. Tao)*,
  [arXiv:math/9810180](https://arxiv.org/abs/math/9810180), §2, Proposition 1, p. 5.
* William Fulton, *Eigenvalues, invariant factors, highest weights, and Schubert calculus*,
  [arXiv:math/9908012v3](https://arxiv.org/pdf/math/9908012v3#page=14), (10), p. 5, and Theorems 11
  and 12, pp. 14–15.
* R. C. King, C. Tollu and F. Toumazet, *Factorisation of Littlewood–Richardson coefficients*, J.
  Combin. Theory Ser. A 116 (2009), 314–333,
  [doi:10.1016/j.jcta.2008.06.005](https://doi.org/10.1016/j.jcta.2008.06.005), Theorem 1.4, p. 315.
* Allen Knutson, Terence Tao and Christopher Woodward, *The honeycomb model of GL(n) tensor products
  II: Puzzles determine facets of the Littlewood–Richardson cone*,
  [arXiv:math/0107011v2](https://arxiv.org/pdf/math/0107011v2): Theorem 1, p. 3; rigid puzzles, p. 4;
  Theorem 2, p. 6; gentle paths, §4.1, p. 14; Theorem 6, p. 17; breathing, §4.2, pp. 18–21;
  Lemma 8, p. 21; Proposition 4, p. 22; Fulton's conjecture, §6.1, p. 26.
