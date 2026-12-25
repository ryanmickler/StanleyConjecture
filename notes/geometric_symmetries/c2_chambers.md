# The chambers of the Plücker frame for C = 2

The triple $T_\star=((2,1),(2,1);(3,2,1))$ has Schur coefficient C = 2, and its tangent cone
is the cone over Gr(3,6). This note gives a rule for the Stanley expansion of each chamber of
the Plücker frame, in terms of the Petersen graph on the ten boxes. We found the rule in
December 2026 by reading the recorded expansions.

An exact computation checks the rule in 912 different chambers. These are the chambers that
the Weyl symmetry group reaches from six recorded representatives. By the computed
classification of Section 1 they are all the chambers, but Lean states that classification
as propositions and does not prove it. The rule has no written proof and no Lean statement.

**Definitions.** A frame pairs the coordinates of a cone, two for each box, and marks one
coordinate of each pair as upper.
A weight on the coordinates is a frame weight when the two coordinates of each
box have weights with the same sum. It is generic when the initial ideal of the cone for
this weight is stable under the frame torus. A chamber is a class of generic weights with
the same initial ideal. A Stanley expansion of a chamber writes the cycle of its initial
ideal as a sum of the coordinate subspaces of Stanley diagrams with nonnegative
multiplicities. The [Weyl symmetry group](weyl_symmetry.md#the-symmetry-groups) acts on chambers and sends
a Stanley expansion of a chamber to a Stanley expansion of the transformed chamber. It sends
the diagrams of largest multiplicity to those of the transformed chamber. A chamber has an
attracting diagram when one diagram has strictly the largest multiplicity. A chamber with
tied maxima has none.

## 1. The chambers

The coordinates are the Plücker coordinates $p_S$ for the twenty 3-subsets $S$ of
$`\{0,\dots,5\}`$. The cone is the affine cone over Gr(3,6), `Yideal 3` in Lean. The Plücker
frame pairs $p_S$ with $p_{S^c}$. A box is a pair $`\{S,S^c\}`$, and there are ten boxes. A
transversal chooses one coordinate in each box, and its coordinate subspace is the subspace
on which the chosen coordinates vanish. A frame weight $\omega$ assigns an integer
$\omega_S$ to each 3-subset, with the same sum $\omega_S+\omega_{S^c}$ for every box.

A 2-(6,3,2) design is a set of ten 3-subsets, one from each box, such that every pair of
points lies in exactly two of them. There are twelve such designs. The vector of a design is
$+1$ on the design and $-1$ off it. Six of the twelve vectors, $d_1,\dots,d_6$, have sum
zero (`dVec` in Lean, key `d_vectors` of
[`checks/chamber_fan_c2.json`](../../checks/chamber_fan_c2.json)). For a frame weight
$\omega$ put

```math
x_i(\omega):=\sum_S d_i(S)\,\omega_S,\qquad i=1,\dots,6.
```

Then $x_1+\dots+x_6=0$. Suppose that the largest $\lvert x_i\rvert$ is attained at a single
index $i$. Let $\varepsilon$ be the sign of $x_i$, and let $\Gamma$ be the graph on the five
other indices in which $`\{a,b\}`$ is an edge when $`\varepsilon\,(x_a+x_b)>0`$. The triple
$(i,\varepsilon,\Gamma)$ is the type of $\omega$ (`chamberType` in Lean). Lean proves that
$\Gamma$ has no two disjoint edges
([`UnionCorr.FrameSums.C2.c2NoDisjoint`](../../StanleyConj/S6StanleySums.lean)).

Our unpublished brief `stanley_sums_weyl_action_lean_brief.md` (9 December 2026, Part 2)
records the following computation with the unpublished script `positivity_chamber_fan_c2.py`
(Mickler, `hidden_structure_2/code`). The names in parentheses are the propositions that
state each item in [`S6StanleySums.lean`](../../StanleyConj/S6StanleySums.lean).

1. A frame weight is generic exactly when no two of the $x_i$ sum to zero and the largest
   $\lvert x_i\rvert$ is attained at a single index (`C2Generic`).
2. Two generic weights lie in the same chamber exactly when they have the same type
   (`C2Chambers`). Every type occurs, so there are $12\cdot 76=912$ chambers (`C2Card`).
3. When $\Gamma$ has $e$ edges, the Stanley expansion of the chamber has one transversal of
   multiplicity $7-e$, ten of multiplicity 2 and $15+e$ of multiplicity 1
   (`C2StanleySums`).
4. The Weyl symmetry group has six orbits on the chambers, one for each isomorphism type of
   $\Gamma$ (`C2OrbitSizes`).

| Graph $\Gamma$ | Edges | Largest multiplicity | Transversals | Chambers |
|---|---|---|---|---|
| no edge | 0 | 7 | 26 | 12 |
| one edge | 1 | 6 | 27 | 120 |
| path with two edges | 2 | 5 | 28 | 360 |
| triangle | 3 | 4 | 29 | 120 |
| star with three edges | 3 | 4 | 29 | 240 |
| star with four edges | 4 | 3 | 30 | 60 |

The script finds the chamber of a generic weight from a reduced Gröbner basis for a term
order that refines the weight. It checks that the initial ideal has the Hilbert series of
the Plücker ideal. It crosses the facets of the chambers until every facet of every type
leads to a type it has already found. The brief compares the count 912 with a second count:
the 15 hyperplanes $x_a+x_b=0$ have 882 regions, and 30 of these regions are cut in two by a
hyperplane $x_a=x_b$.

## 2. Box labels and the Petersen graph

Fix an index $i$. At each 3-subset $S$, three of the six values $d_1(S),\dots,d_6(S)$ are
$+1$ and three are $-1$. These signs split the six indices into two triples, and $S^c$ gives
the same split. The triple that contains $i$, without $i$, is a pair of the five other
indices, which labels the box $`\{S,S^c\}`$. The ten boxes receive the ten different pairs.

Join two boxes when their labels are disjoint. The resulting graph is the Petersen graph.
The edges of $\Gamma$ are pairs of the five indices, so they are boxes. Two edges of
$\Gamma$ share an index, so no two of these boxes are joined, and $\Gamma$ is an independent
set of the Petersen graph. Up to the symmetries of the Petersen graph, its independent sets
are of six kinds, the six isomorphism types of $\Gamma$ in the table above.

## 3. The rule

Let $X$ be the transversal that chooses, in each box, the 3-subset that is not in the design
of $`\varepsilon\,d_i`$. The brief, item 4, describes the transversal of largest
multiplicity in this way. For a set $F$ of boxes, let $X_F$ be the transversal obtained
from $X$ by switching the boxes in $F$. For a box $g$, let $N(g)$ be the set of its three
neighbours in the Petersen graph. Let $P_\Gamma$ be the graph obtained from the Petersen
graph by replacing the three edges at each box $g$ of $\Gamma$ with the triangle on $N(g)$.
When $\Gamma$ has $e$ edges, the rule says that the Stanley expansion of the chamber of type
$(i,\varepsilon,\Gamma)$ is

```math
(7-e)\,X+2\sum_{v\notin\Gamma}X_{\{v\}}+\sum_{\{u,v\}\in E(P_\Gamma)}X_{\{u,v\}}+\sum_{g\in\Gamma}\bigl(2X_{N(g)}+X_{N(g)\cup\{g\}}\bigr).
```

The three neighbours of a box are pairwise not joined, so each triangle adds three new
edges. Two boxes of $\Gamma$ are not joined, and in the Petersen graph two boxes that are
not joined have exactly one common neighbour. So the triangles on the sets $N(g)$ have no
common edge, and the edges removed at different boxes of $\Gamma$ are different. Hence
$P_\Gamma$ has 15 edges, and the rule has $26+e$ transversals:

- $X$, with multiplicity $7-e$;
- ten with multiplicity 2, namely the $10-e$ boxes outside $\Gamma$ and the $e$ sets $N(g)$;
- $15+e$ with multiplicity 1, namely the 15 edges of $P_\Gamma$ and the $e$ sets
  $`N(g)\cup\{g\}`$.

This agrees with item 3 of Section 1. The multiplicities sum to 42, the degree of
Gr(3,6). When $\Gamma$ has no edge, the rule gives a 26-term expansion: $X$ with
multiplicity 7, one term with multiplicity 2 for each box and one term with multiplicity 1
for each edge of the Petersen graph. In
[Mickler's 26-term Petersen sum](../stanley_sums/petersen_triple.md) the vertices of the graph are
his ten flips, one of which changes three boxes of the triple. Lean matches the two tables of 26
terms after an explicit symmetry
([`S6DirectStanleySum.lean`](../../StanleyConj/S6DirectStanleySum.lean)).

## 4. Walls

The data file records the facets of each of the six representative chambers and the orbit
of the chamber behind each facet (keys `facets_x` and `neighbours`). There are two kinds of
wall.

- A wall $x_a+x_b=0$ with $a$ and $b$ different from $i$. Crossing it keeps $i$ and
  $\varepsilon$ and adds or removes the edge $`\{a,b\}`$ of $\Gamma$.
- A wall $\lvert x_i\rvert=\lvert x_j\rvert$, on which the index of the largest
  $\lvert x\rvert$ changes. These walls join a triangle to a star with three edges, or two
  stars with four edges.

The number of walls of each kind from one chamber of the first type to chambers of the
second type is as follows.

| From | To | Walls $x_a+x_b=0$ | Walls $\lvert x_i\rvert=\lvert x_j\rvert$ |
|---|---|---|---|
| no edge | one edge | 10 | |
| one edge | no edge | 1 | |
| one edge | path | 6 | |
| path | one edge | 2 | |
| path | triangle | 1 | |
| path | star with three edges | 2 | |
| triangle | path | 3 | |
| triangle | star with three edges | | 2 |
| star with three edges | path | 3 | |
| star with three edges | triangle | | 1 |
| star with three edges | star with four edges | 1 | |
| star with four edges | star with three edges | 4 | |
| star with four edges | star with four edges | | 1 |

The figure shows the graph $\Gamma$ of each type and, next to it, the number of chambers of
that type. A solid line stands for walls $x_a+x_b=0$ and a dashed line for walls
$\lvert x_i\rvert=\lvert x_j\rvert$. The number at each end of a line is the number of walls of
one chamber of the type at that end.

![The six types of chambers for C = 2, ordered by the number of edges of their graphs, with the walls between them](../../docs/chamber-types.svg)

For each pair of types, the number of chambers of the first type times the walls from it
equals the number of chambers of the second type times the walls back.

Take the chamber with no edge and the neighbouring chamber with one edge $g$, across the
wall of the box $g$. They have the same $i$, $\varepsilon$ and $X$. By the rule, the
difference of their expansions is

```math
X+2X_{\{g\}}+\sum_{n\in N(g)}X_{\{g,n\}}-\sum_{\{n,n'\}\subset N(g)}X_{\{n,n'\}}-2X_{N(g)}-X_{N(g)\cup\{g\}}.
```

It has ten terms, its multiplicities sum to zero, and each of its transversals agrees with
$X$ outside the four boxes $g$ and $N(g)$. For the recorded representatives, Lean proves that
the two tables differ by a formula on these four boxes
([`UnionCorr.FrameSums.C2.petersenWall_table_difference`](../../StanleyConj/S6StanleyChamberWall.lean)).

![Two copies of the Petersen graph on the ten boxes. In the second the box 24 is filled, its three edges are dashed and the triangle on its neighbours is thick.](../../docs/chamber-wall.svg)

The figure shows the representative with $i=3$, where the labels are pairs from
$`\{1,2,4,5,6\}`$. At the left is the graph $P_\Gamma$ for the chamber with no edge, which is the
Petersen graph. At the right is $P_\Gamma$ for the neighbouring chamber across the wall of the
box $g=24$: the three edges at 24 are replaced by the triangle on $`N(g)=\{15,16,56\}`$.

## 5. Verification

Both checks ran on 14 December 2026 and passed.

- `python3 scripts/render_chamber_figures.py`, from the repository root, takes about two
  seconds. Before it draws the figures it checks the following against
  `checks/chamber_fan_c2.json`.
  - The box labels of Section 2 and the independence of $\Gamma$.
  - The rule of Section 3 for the six recorded representatives.
  - The two kinds of wall, their counts and the balance of the counts in Section 4.
  - The support of the difference across the wall of the box $g$.
  - The rule in the transformed chambers. The script applies each of the 1440 elements of
    the Weyl symmetry group (the permutations of $`\{0,\dots,5\}`$, with or without the
    complement of 3-subsets) to the six representative weights. For each of the 8640
    transformed weights it checks three things: the weight satisfies the criterion of item
    1, $X$ is given by the design of $`\varepsilon\,d_i`$, and the rule gives the transformed
    expansion. Transformed weights of the same type have the same transformed expansion.
    The transformed weights have 912 different types, and the expansions of different types
    are different.

  The checks do not use Lean. They take the recorded expansions as given.
- `sage -python -B checks/stanley_chambers.py c2` takes about five seconds. From the Plücker
  relations it recomputes, exactly over ℚ, the initial ideals and the Stanley expansions for
  the six representative weights, and it compares them with the recorded expansions. It
  checks that the translates of the six expansions are 912 different expansions. It also
  recomputes the expansion of the chamber with one edge in the coordinates of
  [`S6DirectStanleySum.lean`](../../StanleyConj/S6DirectStanleySum.lean), and it checks the
  wall between the chambers with no edge and with one edge: their common facet, and the
  equality of their `K`-polynomials after restriction to the wall. It does not enumerate the
  chambers.

## 6. What is established

- **Exact computation.** The six recorded expansions are the Stanley expansions of the
  chambers of the six recorded weights (`checks/stanley_chambers.py`).
- **Lean proof.** The Weyl symmetry group maps the chamber of a weight to the chamber of the
  transformed weight (`UnionCorr.FrameSums.Chamber.smul_ofWeight`). It maps a Stanley
  expansion of the first chamber to a Stanley expansion of the second
  ([`UnionCorr.FrameSums.Chamber.expansion_smul`](../../StanleyConj/GenStanleyChambers.lean)).
  For this frame, the Weyl symmetry group consists of the 1440 permutations of
  $`\{0,\dots,5\}`$, with or without the complement of 3-subsets
  ([`UnionCorr.FrameSums.C2.frameSymmC2`](../../StanleyConj/S6StanleySums.lean)).
- **Consequence.** The rule gives the Stanley expansion of each of the 912 different
  chambers that contain a translate of a representative weight. This combines the two
  points above with the checks of `scripts/render_chamber_figures.py`.
- **Computed, not proved.** These 912 chambers are all the chambers (items 2 and 4 of
  Section 1, `C2Chambers` and `C2StanleySums`).
- **Not done.** A written proof of the rule and a Lean statement of it.

## 7. Lean results on chambers and exact checks

| Result | Status |
|---|---|
| Action of the Weyl symmetry group on chambers, and equivariance of the diagrams of largest multiplicity | Proved in [`GenStanleyChambers.lean`](../../StanleyConj/GenStanleyChambers.lean). Uniqueness of Stanley expansions is proved. The existence of a Stanley expansion for arbitrary triples is a hypothesis in Lean. |
| Chamber-wall congruence | [`GenStanleyChamberWalls.lean`](../../StanleyConj/GenStanleyChamberWalls.lean) proves that two refinements of a common wall ideal have the same restricted `K`-polynomial. Their difference in the grading of the frame torus is divisible by `1 - e^χ` when restriction kills exactly the multiples of `χ`. The Weyl symmetry group transports the congruence by acting on both chambers and on the character. The identity for refinements of weights is proved in [`GenInitialRefinement.lean`](../../StanleyConj/GenInitialRefinement.lean). These results do not require a Stanley expansion or Claim K. |
| Jack evaluation in each chamber of a triple | Lean proves the evaluation, with a sign, from the existence of a Stanley expansion, its compatibility with the triple and the union theorem for Jack polynomials (`TripleFrame.evalJack_chamberClass`). The transport by the Weyl symmetry group needs neither these geometric hypotheses nor the hook choices of the diagrams. |
| ν = (2,1^k), λ/μ a vertical strip in four columns, C = 3 | An exact check computes three sample cycles of degree 287, with 151, 152 and 161 diagrams, each with a unique maximizer. |
| ν = (2,1^k), λ/μ a vertical strip in three columns, C = 2 | Lean verifies the attracting diagrams of the six tables of representatives recorded in the library. An exact check ([`checks/stanley_chambers.py`](../../checks/stanley_chambers.py)) matches all six cycles of initial ideals and verifies that their translates give 912 distinct sums. Lean does not prove that these are all the chambers. |
| [Petersen sum](../stanley_sums/petersen_triple.md) and 27-term alternate | In [`S6DirectStanleySum.lean`](../../StanleyConj/S6DirectStanleySum.lean), the tables of multiplicities match the representatives of the chambers with no edge and with one edge, respectively, after explicit permutations. The theorems that realize these sums as chambers assume that the initial ideals are those computed. |
| Wall between the chamber with no edge and a chamber with one edge | [`S6StanleyChamberWall.lean`](../../StanleyConj/S6StanleyChamberWall.lean) verifies the primitive character of the wall, the signs of the two perturbations, the common attracting diagram, and the four-box formula for the difference of the 26- and 27-term tables. The application in Lean assumes that the wall ideal is homogeneous and the two identifications of initial ideals. The exact Sage check verifies those conditions for the Plücker model, the common facet and both cycles. It also verifies that the restricted `K`-polynomials are equal although the `K`-polynomials in the grading of the frame torus differ. |
| Mickler's seven-parameter window conjecture | [`S6MicklerWindows.lean`](../../StanleyConj/S6MicklerWindows.lean) states the conjecture with the marked cells and exterior hook factors of both families in the paper. Lean proves the all-zero case in the paper's coefficient convention and reduces the extra-row family to an explicit double Pieri identity. The general identities remain open in Lean. |
| ((3,2,1),(2,2);(4,3,2,1)) | Exact checks match the 250 cycles of the quadratic model recorded from a chamber walk and find two weights with tied maxima among 30 sampled generic weights. The chamber walk is not exhaustive. |

The exact checks are in [`checks/stanley_chambers.py`](../../checks/stanley_chambers.py). They include
a recomputation of the 27-term cycle in the coordinates of
[`S6DirectStanleySum.lean`](../../StanleyConj/S6DirectStanleySum.lean), but do not certify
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
vertical strip in three columns. Independently, [`checks/mickler_windows.py`](../../checks/mickler_windows.py)
tests the 26-term window identity over the rational function field in the Jack parameter. It
reads the Lean definitions and checks 21 row-branch and 30 column-branch instances with gaps in
`{0,1}` and output size at most 9 against Sage's integral Jack basis.
