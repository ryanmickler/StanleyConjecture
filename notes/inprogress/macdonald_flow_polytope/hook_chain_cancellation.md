# Cancelling repeated lattice edges in the hook resolution

**14 December 2026. Written proof, Lean matrix theorems and exact checks.**
Let $\mu=(2,1^k)$, of size $k+2$. Assume the ordinary
Littlewood–Richardson coefficient of $T=(\mu,\nu;\lambda)$ is
positive. Let $n$ be the number of growing columns of $\lambda/\nu$.
Use the ambient space and the resolution in the
[hook resolution note](hook_resolution.md), which writes the first
input as $(2,1^{k-2})$, so that its k is the size.

**Result.** Choose a triangulation of
[Mickler's cone](hook_triangulation.md#1-which-polytope-occurs) with a
maximizing cost (§2). The staircase triangulation has one in every
size. The
[repeated-edge involution](hook_triangulation.md#3-cancellation-in-the-full-bounded-sum)
then lifts to simultaneous cancellations in the conormal resolution F.
Each cancels a pair of homogeneous generators of equal shift joined by
a unit entry of the differential. The remaining free terms of F are
indexed by a face G, a direct mask P disjoint from G and the original
form labels. The new differential has correction terms through the
cancelled pairs (§3). Already at $n=3$, deleting the matched rows and
columns of the differential gives a map whose square is nonzero (§5).

Section 4 gives the lift to a resolution of the **actual** union
tangent cone for every supported hook. In the smooth cases one must
distinguish the original form labels from the additional degree
corrections of the hook resolution. The argument gives a choice of
resolution with the stated cancellations. It does not assert that an
arbitrary resolution with the same characters has these matrix entries.

**Proof status.** Lean proves the staircase cost inequality, invertibility
of the finite matched block and the retraction given the matrix
hypotheses. The geometric construction of F, verification of the
differential hypotheses for F, and passage to the tangent cone are
written proofs. The inputs are those in
[§8 of the hook resolution](hook_resolution.md#8-verification-and-scope).
The open-face expansion is the lemma `thm:triexpansion` of Mickler,
*Macdonald Littlewood–Richardson coefficients via congruences*,
unpublished manuscript `hidden_structure_2/wall_factorization.tex`,
version of 5 September 2026 (Git blob
`01e14a87271fab179fea2e302f5acce9b64ee76a`, commit `340f07f6`). The
cancellation argument here is our further deduction.

## 1. Where the unit appears

Use the conormal ring L over the polynomial ring $S=\mathbb C[A,B]$
of [the one-vertex resolution, §§1 and 3](one_vertex_resolution.md#1-the-complex-indexed-by-flows).
The entries of both matrices have ordinary degree one. Set $m:=2n-1$,
$M_{ij}:=Z_i X_j$ and $D:=\prod_i M_{ii}$. Work first in the
independent node weights and β. A label consists of a binary mask P,
through margins $(\rho,\sigma)$, and a form label, defined below. Let
$(r,c)$ be the total margins, obtained by adding the margins of P to
the through margins. Let H be the set of occupied through endpoints,
counting rows and columns separately.

For nonempty H and a form degree p, the form labels are a basis of

```math
W_p(H):=\bigwedge^p\ker\left(\epsilon:\mathbb C^H\longrightarrow
\mathbb C\right),
\qquad \epsilon=(+1\ \text{on rows},-1\ \text{on columns}).
```

Use the same basis whenever H agrees. The homological degree, ordinary
degree and torus character of a generator are respectively

```math
|P|+m-p,\qquad
2(m-p)-n+\sum_i r_i,\qquad
\frac{\beta^{m-p}}{D} Z^r X^c.
```

Write U for the unique nonnegative integral table on a face of the
chosen triangulation with margins $(\rho,\sigma)$. The combined table
is $J:=P+U$. We use J here to distinguish it from the matrix A in
the graph equations. A repeated box e has $J_e\ge 2$. Choose one such
box as a function of J alone. The upper member has $P_e=1$ and the
lower member has $P_e=0$. Writing $E_e$ for the single-entry table,
the upper-to-lower move is

$$ (P,U)\longmapsto(P-E_e,U+E_e) $$

Both through tables have the same positive support, since $U_e\ge 1$
at the upper member. Thus H is unchanged and nonempty. Keep the
entire form label. The two shifts agree and the homological degree
drops by one.

**Matrix entry.** Reduce the one-vertex complex modulo all A and B
entries. The critical differential vanishes. The graph differential
deleting $e=(i,j)$ is, up to the Koszul sign, multiplication by
$y_i x_j$ from the equation $A_{ij}-y_i x_j$. In the logarithmic form
basis this is the map induced by inclusion of the old occupied set
in the new one. On the selected pair it is the identity up to sign.

To check this after splitting the Čech complex, start in nonzero
through weight. All those classes are in Čech degree zero, by
[the calculation of forms](one_vertex_resolution.md#3-a-resolution-before-imposing-the-margin-bound).
A transferred term involving a Čech homotopy lowers Čech degree, and
each graph map preserves it. Hence only a single graph deletion
contributes from these sources modulo the variables. The possible
higher terms **from** zero through flow do not enter the matched
block. The zero-flow source is never matched. The elimination of
infeasible totals also leaves this block unchanged modulo the variables,
since the reduced maps preserve the total margins and p. The same
argument can instead start before any infeasible totals are eliminated
(§3).

## 2. Why all chosen entries can be used at once

A maximizing cost for the chosen triangulation is an additive function
w on integral tables with the following property. If U is the table
on a face with given margins, then every other nonnegative integral
table with the same margins has strictly smaller cost. This is
regularity of the triangulation in the maximizing convention, restricted
to integral tables (Lean `Triangulation.Maximizes`). For the staircase
in zero-based indices take

$$ w(U):=\sum_{i,j}(n-i)(n-j)U_{ij} $$

This is the sum of all initial rectangle sums. Each such sum is at
most the smaller of the corresponding two cumulative margins, and the
staircase table attains all these bounds at once. Equality in every
rectangle recovers the entries by differences.

Consider a deletion of a direct letter f from an upper member with
combined table J. Its target mask is $Q:=P-E_f$. The table $U+E_f$
has the required new through margins. Replacing it by the table V on
a triangulation face gives the target combined table $J':=Q+V$. Thus

$$ w(J')\ge w(J) $$

Equality forces $V=U+E_f$, so $J'=J$. In this case the selected
repeated box is still e. To reach a **lower** member the deleted letter
must have been e itself. The form map is then diagonal in our bases.
Consequently every other nonzero constant entry from an upper to a
lower member strictly increases the cost. This includes deletions which
change the through support.

Order the rows by their partner columns. Within a fixed homological
step, every entry of positive polynomial degree strictly decreases
the ordinary generator degree. At equal ordinary degree the preceding
argument orders the off-diagonal entries by strictly increasing cost.
Thus the matched block has determinant the product of its diagonal
entries, each equal to $1$ or $-1$. One may see this directly in the
determinant expansion. A permutation of nonzero entries preserves the
sum of ordinary degrees, then the sum of costs, so it fixes every
index.

## 3. The transferred differential

Write $\mathcal X$ for the upper free summands, $\mathcal Y$ for their
lower partners and $\mathcal C$ for all the other generators. For two
of these summands write $d_{\mathcal S\mathcal T}$ for the component of
d from $\mathcal T$ to $\mathcal S$. Identify the bases of $\mathcal X$
and $\mathcal Y$ by the matching, with the homological shift
understood. Put $g:=(d_{\mathcal Y\mathcal X})^{-1}$. The induced free
differential on $\mathcal C$ is

```math
d_{\mathrm{new}}=d_{\mathcal C\mathcal C}-d_{\mathcal C\mathcal X}\,g\,d_{\mathcal Y\mathcal C}.
```

Indeed $\mathcal X$ together with $d\mathcal X$ forms a contractible
subcomplex, since the projection $d\mathcal X\to\mathcal Y$ is
invertible in the chosen coordinates. Quotient
by this subcomplex. In the quotient, to represent a vector x by its
retained coordinates, use the projection π, the inclusion ι and the
homotopy θ given by the following formulas. Vectors are written with
components in $\mathcal X$, $\mathcal Y$ and $\mathcal C$, in this
order, and ξ lies in $\mathcal C$.

```math
\pi(x)=x_{\mathcal C}-d_{\mathcal C\mathcal X}\,g\,x_{\mathcal Y},\qquad
\iota(\xi)=(-g\,d_{\mathcal Y\mathcal C}\,\xi,0,\xi),\qquad
\theta(x)=(g\,x_{\mathcal Y},0,0).
```

Then $\pi\iota=1$ and $\iota\pi=1-d\theta-\theta d$. The comparison
maps commute with the differentials, and the transferred differential
squares to zero.
All maps respect the torus and ordinary shifts. The homotopy raises
homological degree by one. The quotient is again a free resolution
with the augmentation induced on degree zero.

**An alternative proof of the margin bound.** Before imposing the
bounded return condition, there are finitely many labels of each
ordinary degree and a uniform lower bound on those degrees. For any
fixed starting degree, the rows and columns of the matched block of
that degree or less form a finite block. Its inverse agrees on that
subspace with the inverses for larger cutoffs, by triangularity. Thus
the inverse on the direct sum sends each generator to a finite sum.
If a total is infeasible then every combined table has a repeated
entry, since a binary combined table would itself be a return witness.
So the contraction removes every infeasible term as well. Restricting
the matching to infeasible totals gives just the margin bound.

The remaining terms in F have binary combined table, equivalently a
face G with one copy of each through edge and any subset P of the
complement. At the empty face keep the original zero-flow generators
in degrees $|P|+m-2p$ for $0\le p < n$. The cancellation preserves the
total character summed over each pair. The pointwise label identity
of the original resolution is a statement **before** cancellation.

## 4. Passage to the union tangent cone

The following cases use the local models and exact sequences of the
[hook resolution](hook_resolution.md). Split the pairs before
adjoining free variables and tensoring with the Koszul complex on
the independent linear equations. Tensoring a split pair with a
complex keeps it contractible by the tensor product sign convention.

**Vertical strip in at least four growing columns.** Use
[the two extensions, (2)–(4)](hook_resolution.md#4-vertical-strips-in-four-or-more-columns).
The nonreduced matrix cone has a resolution with diagonal blocks

```math
F\otimes\mathcal K(b),\qquad
[\beta v,n]\,\mathcal K(A,b),\qquad
[v,1]\,\mathcal K(A,ab).
```

Here a and b are pivot coordinates, $v=\beta^{n-1}/D$, and the
brackets shift weight and ordinary degree. Only the first block has
positive through flow. Its matched matrix is invertible for each
copy of F. The Koszul differential on b is triangular between the
copies, and the extension maps into the zero-flow blocks do not
affect invertibility. Equivalently, use the retracted F in the two
extensions and lift the maps as in (4) there. This retains the
nilpotent class of $ab$ in the cone ring.

**Vertical strip in three columns.** On the regular section,
[formula (6)](hook_resolution.md#5-three-columns-and-the-signed-contribution-at-one-point)
has F, a shifted copy of F and a shifted Koszul block at zero through
flow. The mapping cones are triangular in these summands. Lift
through the regular pivots. The matched matrix reduces to the same
one modulo the pivots. Its determinant has ordinary degree zero
because partner shifts agree. Its nonzero value modulo the pivots is
therefore the determinant itself. This includes three isolated corners.

**Vertical strip in two columns.** Split the matched pairs in (6)
first and shorten the remainder to the Koszul resolution on B and
$\det A$. The construction in
[§6](hook_resolution.md#6-two-smooth-cases) replaces the determinant
by a in this minimal part. Keep the matched pairs unchanged. The
32 additional generators for strict degrees correct the 16 changed
Koszul shifts and are separate from the matched form labels.

**One horizontal adjacency.** Evaluate the auxiliary resolution (3)
at the fixed rank-one pivot. Its matched matrix was invertible over
the polynomial ring and is still invertible at the pivot. Split it
before decomposing the remaining complex into pairs and homology.
The homology gives the normal Koszul resolution of the smooth cone
by [§6](hook_resolution.md#6-two-smooth-cases). The original partners
have equal prescribed ordinary degree as well as equal torus weight,
so these split pairs require no grading correction. Apply the
strict-degree correction only to the remaining labels. For the empty
second input use the diagonal and the extended ambient convention
of the same section.

In the smooth cases this gives a choice of resolution with the
original repeated pairs split off. Extra copies used to correct
ordinary degrees are assigned to the saturated fibre in §6. The
involution only prescribes partners for the original form decorations.

## 5. Why deleting rows and columns fails

Take $n=3$, $p=0$ and total margins $((0,2,2),(1,2,1))$. Number
the lattice edges $e=3i+j$ starting at zero in both indices. Write
$[4,5]$ for a mask and $[\ ]$ for the empty mask. Use the staircase
and the least repeated edge. Choose Koszul signs so the reduced
boundary deletes letters with alternating signs.

The column $[4,5]$ is retained. The column $[5,7]$ is paired with
the row $[5]$, since their combined table has a double entry at 7.
The two boundaries are

```math
d[4,5]=[5]-[4],\qquad d[5,7]=[7]-[5].
```

Dropping row $[5]$ gives $-[4]$ for the first boundary. Its boundary
is minus the empty mask. In the quotient $[5]=[7]$, so

```math
d_{\mathrm{new}}[4,5]=[7]-[4],\qquad
d_{\mathrm{new}}^2[4,5]=[\ ]-[\ ]=0.
```

This correction is already necessary in the reduced conormal complex,
before any of the extension maps of §4.

## 6. Generator counts and exact checks

A face G admits $2^{n^2-|G|}$ complementary masks. Each nonempty face
with h incident vertices contributes $2^{h-1}$ form labels per mask.
The empty face contributes n per mask. In the staircase a chain
using s rows and t columns visits them in order. After fixing those
rows and columns it takes horizontal, vertical and diagonal steps.
For δ diagonal steps the number of edges is $l=s+t-1-\delta$ and the
number of such chains is

```math
\binom ns\binom nt\binom{l-1}{\delta}\binom{l-1-\delta}{s-1-\delta},
\qquad 0\le \delta < \min(s,t).
```

The counts by s, t and l are independent of the triangulation. Group
the integral points of Mickler's cone with s occupied rows and t
occupied columns by through mass, and let z mark the through mass.
Each open face with l edges contributes the series $`(z/(1-z))^l`$ by
the integral open-face partition.
There are finitely many possible l, and the different lowest powers of
z determine the counts successively. The count works for every
triangulation. The simultaneous cancellation proof uses a maximizing cost.

| n | Original generators of F | Cancelled pairs in F | Retained generators of F | Retained vertical matrix generators |
| --- | ---: | ---: | ---: | ---: |
| 2 | 304 | 40 | 224 | 512 |
| 3 | 293,736 | 112,052 | 69,632 | 140,288 |
| 4 | 2,647,195,456 | 1,272,348,576 | 102,498,304 | 205,258,752 |
| 5 | 170,660,831,139,920 | 85,010,205,625,384 | 640,419,889,152 | 1,280,973,996,032 |

The original counts come from [the hook checks](hook_resolution.md#8-verification-and-scope).
The last column includes two copies of the retained F plus the
zero-flow correction blocks, before the independent linear equations.
For n at least four the correction has $4\cdot 2^{n^2}$ generators.
At three and two columns it has $2\cdot 2^{n^2}$, with 32 extra at
two columns for strict degrees.

Run the [exact checker](../../../checks/check_hook_chain_cancellation.py)
at the repository root with Python 3.

```sh
python3 -B checks/check_hook_chain_cancellation.py
```

On 14 December 2026 the check covered all 15 feasible totals for
$n=2$ and all 328 for $n=3$, with every $0\le p\le 2n-1$. It starts
with the reduced Euler contraction model in
[the one-vertex note, §7](one_vertex_resolution.md#7-deriving-the-minimal-betti-characters-from-the-flows).
It eliminates the vertical contraction pairs, checks the signed unit
entries and the cost order, and performs the repeated-edge cancellations
with the correction of §3. It checks the square at each stage and
compares homology ranks over the rationals in every strand. At three
columns it compares with the function `flow_tor` of
`checks/check_flow_plucker_resolution.py`, which computes the original
ranks up to row and column permutations. At two columns it compares
ranks directly before and after the matching. The Tor of L is
concentrated in homological degrees 0 through $n^2$. This confirms
for $n=2,3$ the projective dimension $n^2$ of the conormal ring
proved in [§7 of the hook resolution](hook_resolution.md#7-shortening-the-complex).

| n | Pairs of flows | Changed columns among those retained | Total dimension of Tor of L |
| --- | ---: | ---: | ---: |
| 2 | 8 | 0 | 36 |
| 3 | 8,614 | 1,480 | 2,176 |

The checks at four and five columns use the counting formula only.
The script does not construct the full polynomial matrices of the
union cone. The retained complex of F still has further unit entries.
For instance, the 69,632 generators at three columns reduce further
to 2,176 in a minimal conormal resolution.

## 7. Lean scope and the next question

All names below are under `MacdonaldFlow.Hook`.
[Matching](../../../StanleyConj/Hook21FlowMatching.lean) proves
`staircase_maximizes`, `Triangulation.Maximizes.strict` and
`Triangulation.Maximizes.matched_det`, then
`Triangulation.Maximizes.matched_isUnit`. The assumptions on the
matrix are `MatchedSupport` and a unit diagonal. The theorem allows
several decorations at one marking. It assumes that the constant
block for these decorations is diagonal in the chosen bases.

[Retraction](../../../StanleyConj/Hook21FlowRetraction.lean) gives the
corrected formula `Cancellation.reduced_apply` and the retraction
`Triangulation.Maximizes.matched_retraction` for a square-zero linear
operator on the sum of the upper, lower and retained terms. The Lean
theorem uses a finite index type for the pairs. It treats the total
module, with the grading and its compatibility verified in the written
proof. Neither module uses admissions.

The open problem for a triangulation without a maximizing cost is to
control the off-diagonal deletions. For a given matching one can test
the square submatrix from upper to lower generators modulo the
variables in each strand. An invertible matrix there suffices, since
partner shifts agree. The sign-reversing involution by itself only
determines the individual diagonal entries.
