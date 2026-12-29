# Hive saturation and Horn inequalities

For partitions $\mu, \nu, \lambda$ of length at most a positive rank $n$, suppose
$|\lambda| = |\mu| + |\nu|$. The Littlewood–Richardson coefficient is positive
exactly when the Horn inequalities indexed by positive proper subset
sizes and positive smaller Littlewood–Richardson coefficients hold.

The Lean theorem is
`UnionCorr.StanleySmooth.Horn.fulton2000_thm_11_12_horn` in
[`SmoothHornSupport.lean`](../../StanleyConj/SmoothHornSupport.lean).
The proof uses no admitted result. The [main note](hives_and_puzzles.md)
defines hives and puzzles and states the related theorems. The
[saturation argument](incidence.md) gives an integer hive from the rational
hive found below.

## Conventions and scope

William Fulton, *Eigenvalues, invariant factors, highest weights, and
Schubert calculus*, [arXiv:math/9908012v3, (10), p. 5](https://arxiv.org/pdf/math/9908012v3#page=5),
associates to increasing positions $i_1 < \cdots < i_k$ the differences
$i_j-j$ in reverse order. Fulton’s [Theorems 11 and 12, pp. 14–15](https://arxiv.org/pdf/math/9908012v3#page=14)
give positivity with recursive index sets and identify them with the
nonvanishing tests in (18). We prove their combined criterion directly.
The library uses one-based decreasing lists in `IndexPartition`. The
equivalence `horn_inequalities_iff_finset` in
[`HiveHornIndex.lean`](../../StanleyConj/HiveHornIndex.lean) subtracts
one to pass to finite sets of zero-based row indices. Necessity is
`horn_inequalities_of_lrCoeff_pos`, by the puzzle identity.

Knutson, Tao and Woodward, *The honeycomb model of GLₙ(ℂ) tensor products II.
Puzzles determine facets of the Littlewood–Richardson cone*,
[arXiv:math/0107011v2, Theorem 2, p. 6](https://arxiv.org/pdf/math/0107011v2#page=6),
sum the constant coordinates at boundary edges labeled 0. Their
[Theorem 3, p. 12](https://arxiv.org/pdf/math/0107011v2#page=12)
assigns a puzzle to each regular facet of BDRY(n) via Lemmas 3 and 4.
A puzzle inequality can be redundant. Our argument for sufficiency
uses neither facet classification nor a genericity assumption. In our
orientation `Hive.puzzle_horn_slack_eq` sums the increments on edges labeled `.one`.
The bottom and left terms enter positively and the diagonal negatively.

## The least feasible shift

Write $m,v,l$ for the bottom, left and diagonal increments. Let each
sequence be weakly decreasing and rational. Trace agreement means that
the diagonal sum equals the sum of the other two sides. Prescribe their
prefix sums on the boundary and extend to a function $g$ on the grid,
zero outside. Let $q$ be `Hive.quadHive n`. Its slack is one on every
rhombus and its three sequences are strictly decreasing.

Assume that no hive agrees with $g$ outside the interior. Minimize $t$
among rational shifts for which the boundary of $g+tq$ is feasible.
A sufficiently large shift works because there are only finitely many
slacks. Any feasible nonpositive shift would give a hive on the original
boundary by adding $(-t)q$. The rational linear program thus has an
attained minimum $t > 0$. The proof in
[`HiveFeasibility.lean`](../../StanleyConj/HiveFeasibility.lean),
`Hive.Grid.least_shift`, uses `Hive.lp_max_exists` with objective $-t$.

Choose a small corner $f$ on this regular boundary by
`Hive.Grid.small_corner`. Suppose a zero-boundary variation $u$ has
slack at least one on every flat rhombus of $f$. Then $u-q$ has
nonnegative slack there. Finiteness gives a positive rational $\varepsilon$
for which $f+\varepsilon(u-q)$ is a hive. Its shift is $t-\varepsilon$, contradicting
minimality. This proves `Hive.Grid.no_strict`.

## A separating cut

Use the incidence equations in [§3 of the saturation proof](incidence.md#3-the-incidence-map).
Each marked pair has a plus node and a minus node. In the cyclic order
vertical, diagonal, horizontal, the side after the shared diagonal gives
the plus equation. Its balance on the gradient of a height function equals
the slack by `Hive.Grid.grad_slack`. The minus equation has opposite
balance. A balance is allowed if it vanishes at unpaired triangles and
takes opposite values on every pair with the plus value nonnegative.

Let $D$ denote the incidence matrix on retained interior edges and
$e_a$ the coordinate vector at a node $a$. Say that $a$ reaches $b$
if some assignment $z$ and some allowed balance $y$ satisfy

$$D z = y + e_a - e_b.$$

This relation is reflexive and transitive. Each free edge permits
transfers both ways. The minus node of a pair reaches its plus node
by taking $z = 0$ and one unit of allowed slack on this pair.
If each plus node reaches its minus node too, adding one such witness
per pair gives an allowed balance with every plus value at least one.
Restoring the deleted diagonals and integrating gives exactly the
variation excluded above. This is `Hive.Grid.variation_or_cut` in
[`HiveCut.lean`](../../StanleyConj/HiveCut.lean).

Consequently some plus node cannot reach its minus node. Label all
nodes reachable from that plus node by 1 and all others by 0. The
labels agree across retained edges. A pair with different labels has
plus label 1 and minus label 0. Give it an internal 10-edge. A pair
with equal labels gives two monochromatic triangles. These are the
rules `ValidUp` and `ValidDown` on the grid.
[`HiveCutPuzzle.lean`](../../StanleyConj/HiveCutPuzzle.lean),
`Hive.Grid.Cut.exists_puzzle`, produces a puzzle with at least one
rhombus, every rhombus flat at $f$.

## The violated inequality

The extension $f-tq$ has the original boundary and slack $-t$ on
each puzzle rhombus. The puzzle identity gives a negative defect for
the selected boundary subsets $I,J,K$ in bottom, left, diagonal order.

```math
\sum_{i\in I}m_i+\sum_{j\in J}v_j-\sum_{k\in K}l_k < 0.
```

Apply the same identity to the two coordinate functions, whose slacks
vanish. It gives $|I| = |K|$ and $|J| = |K|$. Empty subsets have zero
defect, and full subsets have zero defect by trace agreement. Thus the
common size is positive and proper. The puzzle bijection gives a positive
coefficient for the three index partitions, so this test is among the
assumed Horn inequalities.

This proves `Hive.exists_hive_of_horn` in
[`HiveHorn.lean`](../../StanleyConj/HiveHorn.lean). For partition
sequences `Hive.nonempty_ratHive_of_horn` gives a rational hive,
`Hive.nonempty_intHive_of_ratHive` gives an integer hive, and
`Hive.lrCoeff_pos_iff_nonempty_intHive` gives positivity.
