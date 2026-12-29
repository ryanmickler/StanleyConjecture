# Integral hive increments from cuts

If a rational hive has an integral boundary, there is an integer hive with
the same boundary. For partitions this is the saturation theorem of Knutson
and Tao. The Lean proof follows the four steps below and uses no admitted
result. The [main note](hives_and_puzzles.md) gives the definitions. The
[rational Horn argument](horn.md) uses the same incidence equations.

We use the triangular grid of `StanleyConj.TriGridDefs` and the zero
extension and normalization of `Hive.HasBoundary`. The starting point
is the small flatspace condition of Anders Buch, *The saturation
conjecture (after A. Knutson and T. Tao)*,
[§2, Proposition 1](https://arxiv.org/abs/math/9810180), in the form
`Hive.smallFlatspaces_of_no_increasable`. The cut proof and the argument
with an unbounded sequence of integer parameters below are our deductions.

## 1. Corners with small flatspaces

Let $b$ be an integral boundary admitting a rational hive $h$ of rank
$n$. The three sides record the increments of $\nu$, $\mu$ and
$\lambda$ on the left, bottom and diagonal respectively. Let $q$ be
`Hive.quadHive n`, and let $d$ denote its boundary. For each positive
integer $m$, the hive $m h + q$ gives a feasible regular boundary
$m b + d$. We use rational boundary sequences here. The perturbation
can have negative increments.

For any fixed feasible boundary the normalized heights are bounded.
Write $a_{j,i} := h(j+1,i)-h(j,i)$ for a horizontal increment with
$0 \le j < i < n$. The direction 1 slack at $(j,i)$ and the direction
0 slack at $(j+1,i)$ give

$$a_{j,i+1} \ge a_{j,i} \ge a_{j+1,i+1}.$$

Iteration bounds each increment between the extreme bottom increments.
Summing from the prescribed left edge bounds the heights. Rank zero
has just its prescribed origin.

By `Hive.lex_max_corner_exists`, choose a corner $h_m$ maximizing the
sum of all heights on the grid. An increasable set would strictly increase
this sum by `Hive.exists_larger_of_increasable`. Therefore each unit
triangle belongs to at most one flat rhombus. Let $P_m$ be the set of
flat rhombi, recording each in one of the three unoriented directions.

## 2. Eliminate the shared diagonals

Fix one such corner and write $P := P_m$. Pair the two triangles of
each rhombus in $P$. Leave every other triangle unpaired. The pairs
are disjoint as sets of triangles. They can share sides.

Orient all triangles consistently around their interiors. Give each
grid edge a fixed orientation for measuring its height increment.
The equation for an unpaired triangle says that the three signed
increments around it sum to zero. For a pair with cyclic vertices
$A,B,C,D$, let $a,b',c,d'$ be the four directed increments in cyclic
order. Replace the two triangle equations and the flatness equation
by two equations on the perimeter after deleting the shared diagonal.

$$a+c=0, \qquad b'+d'=0.$$

Indeed, either of the two identities for a height function says
$h(A)+h(C)=h(B)+h(D)$. Conversely, the two identities imply zero
circulation around the quadrilateral. Restore the diagonal by summing
along either of its two paths on the perimeter, with the same start
and end. Both triangle equations now hold and the heights satisfy
flatness. No deleted diagonal occurs in another pair, since each of
its two adjacent triangles already belongs to this pair.

This system recovers a unique normalized height function. For an
explicit construction, set the origin to zero, integrate along the left
edge, then integrate across each row. In each strip between consecutive
rows start with its left vertical edge. The first triangle gives the
diagonal increment, and the next triangle gives the next vertical
increment. Continue across the strip. The last triangle gives the
diagonal on the outer boundary. This proves that all the prescribed
increments are attained. Outside the triangle use the zero extension.

## 3. The incidence map

The nodes are the unpaired triangle equations and the two separate
opposite-side equations of each pair. The variables are the remaining
interior edges. Move prescribed exterior increments to the right.
Each variable occurs in exactly two equations, with opposite signs.
Each side of a pair occurs in exactly one of its two equations and
has the orientation inherited from its triangle. Thus the system is
$D x = y$, where the column of $D$ for an edge is the difference of
two coordinate vectors. The vector $y$ is integral for integral
boundary increments.

The map $D$ is injective. A nonzero kernel vector gives, by §2, a
nonzero height variation vanishing on the boundary and flat on $P$.
Every other rhombus has strictly positive slack at the chosen corner.
There are finitely many, so adding or subtracting a sufficiently small
positive rational multiple of the variation preserves all inequalities.
The two distinct hives have midpoint the chosen corner, a contradiction.
This argument proves injectivity once for the pattern $P$.

For a chosen edge $e$, take the row of a rational left inverse of $D$
that recovers $x_e$. Regard the row as a function on the nodes.
The function has equal values at the endpoints of every other edge
and increases by one on $e$. Let $S$ consist of the nodes where it
equals its value at the head of $e$. Summing over $S$ gives

$$x_e = \sum_{v \in S} y_v.$$

This is `Hive.exists_cut_of_injective_incidence` in
[`HiveIncidence.lean`](../../StanleyConj/HiveIncidence.lean).
By `Hive.integral_of_injective_incidence`, any rational solution
with integral right-hand side has integral coordinates. The restored
diagonals and the normalized heights are then integral as well.
For this last conclusion one prescribes flatness on $P$.
Other rhombi may also be flat.

## 4. Recover the original boundary

There are finitely many patterns, so one fixed $P$ occurs for
unboundedly many $m$. Choose two such parameters $r < s$ and set

$$H := (h_s-h_r)/(s-r).$$

The boundary of $H$ is $b$, and $H$ is flat on $P$. By §3 its
heights are integral. For every other parameter with the same pattern
the difference $h_m-h_r-(m-r)H$ has zero boundary and is flat on $P$.
Injectivity and normalization give

$$h_m = h_r + (m-r) H.$$

If any slack of $H$ were negative, the same slack of $h_m$ would be
negative for large enough $m$ in this unbounded set. Hence $H$ is a
hive. This uses no continuity assertion about the choice of corner
and no regularity assumption on $b$.

## 5. Lean declarations

- In `StanleyConj.HiveCorner`, `Hive.Grid.bounded` uses two rectangles
  for the bounds in §1. Three vertices of each rectangle lie on the
  boundary. `Hive.Grid.small_corner` gives the required corner.
- In `StanleyConj.HiveGrid`, `Hive.Grid.integrate` integrates the
  increments of a variation. In `StanleyConj.HiveGridRestore`,
  `Hive.Grid.reconstruct` supplies the deleted diagonal. It also allows
  opposite nonzero right-hand sides, useful for the Horn criterion.
- In `StanleyConj.HiveGridIncidence`, `Hive.Grid.column` gives the
  signed endpoints. In `StanleyConj.HiveGridRestore`,
  `Hive.Grid.injective` and `Hive.Grid.whole_of_determines` apply the
  cut argument to the grid.
- In `StanleyConj.HiveSaturation`, `Hive.Grid.integral_hive` proves
  §4. The cut applies to the quotient itself. The two consequences
  are `Hive.nonempty_intHive_of_ratHive` for partitions and
  `Hive.lrCoeff_pos_of_stretch_pos` for any positive stretch.
