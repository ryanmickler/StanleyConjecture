# A formula for the Stanley diagram from a rigid honeycomb

Let $T=(\mu,\nu;\lambda)$ have Schur coefficient one. In French notation,
number rows from the bottom and columns from the left, starting at zero.
Pad widths by zeros. The leg counts boxes above. Treat the three shapes as
separate even when equal. Fix an arm $a$ and leg $\ell$.

The [illustrated examples](examples.md) start from
one-box leaves and use only the binary rule. The [offline explorer](explorer.html)
shows the equations and the rank test for each box. The [proof companion](proof_guide.md)
derives the rule from smoothness and explains the Lean theorems.

## The formula

Pad all three shapes to the output height. Keep the rows $(\rho,i)$
with $\rho_i-\rho_{i+\ell}\le a$. Let $E_T(a,\ell)$ be the coordinate
space on those rows over the rationals. Define a subspace $H_T(a,\ell)$
by the three rules below. At a split keep the parent height for both
children and insert zero on omitted rows when taking intersections.

**Leg zero.** Concatenate the three boundary partitions of each
primitive root component into a vector $d_j$. Write $m_j$ for its
root density. Use the ordinary dot product.

```math
H_T(a,0)=\mathrm{span}\{d_j:m_j>a\}^{\perp}.
```

**Split.** For any horizontal decomposition $T=A+B$ into nonzero
integral honeycombs on the same grid, use

```math
H_T(a,\ell)=\sum_{b=0}^{a}\bigl(H_A(b,\ell)\cap H_B(a-b,\ell)\bigr).
```

**Dualize.** When no split is possible, transpose all three shapes
and swap arm and leg. Make a matrix $M$ on the kept rows and the
kept columns, using the row test on $T^t$ for columns. A box with
arm at least $a$ and leg at least $\ell$ gives a $+1$ in either input
and a $-1$ in the output. All other entries are zero.

```math
H_T(a,\ell)=\{u\in E_T(a,\ell):u^{𝖳}M v=0\text{ for every }v\in H_{T^t}(\ell,a)\}.
```

Stop with $H=E$ whenever no box has the requested exact arm and leg.
If $N_T(a,\ell)$ counts such boxes across the three shapes, the answer is

$$ \boxed{\displaystyle n_L(a,\ell)=\mathrm{codim}_{E_T(a,\ell)}H_T(a,\ell),\qquad n_U(a,\ell)=N_T(a,\ell)-n_L(a,\ell).} $$

**A specific $D_T$.** In each class scan the boxes in order of shape
$\mu,\nu,\lambda$, then bottom to top. Use the class of each box's row
unit vector in $E_T/H_T$. Give it an effective lower hook if this vector
increases the span of the preceding vectors. Give it an effective upper
hook otherwise. Reverse the output labels when recording the diagram.
The [canonical counts theorem](arm_leg_counts.md) gives $G_T=[D_T]$
also for every permutation of the effective states within a class.

Only a single box is needed as a starting case. Rule 1 there gives
$u_{\mathrm{input},0}+u_{\lambda,0}=0$ for $(0,0)$, using the nonempty
input. One can use the split and duality rules everywhere else. The
leg-zero formula evaluates this recursion in one step.

Equivalently, at a split into distinct primitive components $T_j$ take

```math
H_T(a,\ell)=\sum_{\substack{b\in ℕ^h\\ m\cdot b\le a}}\ \bigcap_{j=1}^h H_{T_j}(b_j,\ell).
```

For leg zero this amounts to one linear equation for each root denser
than the arm. At other legs the position of the roots enters through the
intersections. A recursive call never needs a larger arm or leg, up to
exchanging the two.

## Honeycomb conventions

Use the [root decomposition on the grid of side the height of the output](interval_rule.md#1-which-honeycomb-and-which-roots).
The components are the extremal measures of Bercovici, Collins, Dykema,
Li and Timotin, [*Intersections of Schubert varieties and eigenvalue inequalities in an arbitrary finite factor*, v1, Theorem 3.5 and Corollary 3.6](https://arxiv.org/pdf/0805.4817v1#page=18).
Their [puzzle duality, §2, pp. 10–11](https://arxiv.org/pdf/0805.4817v1#page=10)
takes each boundary subset to its reflected complement. Under the
partition convention this transposes each partition. Keep the names of
the two inputs when reflecting the grid. One can equivalently compute
with LR triangles and their [transposition](tableau_splits.md#how-to-find-a-split).

Each split strictly decreases the output size. A primitive component
with more than one output box splits after transposition, by the
[axis count and termination argument](tableau_splits.md#2-why-the-atoms-and-axis-counts-are-canonical).
The two stopping rules cover all smaller triples.

## Proof

This is a written proof. The calculation itself uses only the boundary
arrays, splitting, duality and rational linear algebra. For the proof we
use [the row filtration and its convolution identity](interval_rule.md#3-why-a-sum-gives-intersections-of-flags)
and the [Lagrangian statement](../../../StanleyConj/SmoothOneHook.lean#L658)
from the proof of (S) and 8.5.

### Row annihilators

For a common height $r$ work in the space of all three lists of $r$
rows. On one shape write $d_i=\rho_i$ and set

$$ b_i=d_i-d_{i+\ell},\qquad c_i=d_i-d_{i+\ell+1}. $$

Write $F$ for the row filtration at weight $(a+1,-\ell)$, adding zero
coefficients on rows beyond its original range except for the free
axes. It has a free axis whenever $b_i>a$. On $b_i\le a < d_i$ it records
the coefficient $v_i$ of the tangent arrow

$$ x^{d_i}y^i\longmapsto x^{d_i-a-1}y^{i+\ell}. $$

On remaining rows the coordinate is zero. Outside the original range
$i+\ell < r$ we have $b_i=d_i$, so this convention simply adds a coordinate
filtration with additive jumps. In particular the convolution identity
still holds. Define $H=F^\perp$ for the ordinary dot product. It lies
in $E$ by the free axes. Its codimension there is the dimension of the
lower tangent weight, giving the asserted count by
[the tangent to hook comparison](tableau_splits.md#4-why-the-pivot-signs-are-reversed).
In particular an absent hook gives $H=E$.

At leg zero, the [smooth fixed locus](tableau_splits.md#2-why-the-atoms-and-axis-counts-are-canonical)
multiplies the row polynomials for the roots. In row $i$ the degree
$m_j$ monic factor for root $j$ occurs to power $d_{ji}$, its primitive
width on this row. Varying its coefficient of degree $m_j-a-1$ at the
monomial point gives precisely the boundary vector $d_j$. This
coefficient exists just when $m_j>a$. There are no free axes, giving
rule 1.

For rule 2 choose a common adapted basis for the two row filtrations.
Their jumps $p,q$ are nonnegative since $b_i\ge0$. The dual basis
vector belongs to the annihilator for the sum just when $p+q\le a$.
This is equivalent to $p\le b$ and $q\le a-b$ for some integer
$0\le b\le a$. This proves the split rule. The
[simultaneous basis lemma](interval_rule.md#4-why-all-root-components-have-a-common-basis)
gives exactly the same argument with $m\cdot p\le a$ for all roots at
once. In particular the result is independent of the order of the splits.

### The signed matrix

We prove rule 3 for every triple. On each shape take the opposite
tangent weight $(-a,\ell+1)$. Write $z_i$ for the coefficient of

$$ x^{d_{i+\ell+1}}y^{i+\ell+1}\longmapsto x^{d_{i+\ell+1}+a}y^i. $$

This is an actual coefficient when $c_i>a$. Adjoin arbitrary coordinates
$z_i$ when $c_i\le a$. Set $z_{-1}=0$, and write $\epsilon_\rho$ for
the signs $+1,+1,-1$. We claim that the vectors

$$ u_{\rho i}=\epsilon_\rho(z_i-z_{i-1}) $$

form exactly $H$. When $b_i>a$, multiplying the preceding relation by
$y$ forces $z_i=z_{i-1}$, including the initial zero when $i=0$.
Thus $u$ is supported on the kept rows.

For the [signed trace form](../../../StanleyConj/SmoothLagrangian.lean)
$`\omega_\mu+\omega_\nu-\omega_\lambda`$, the pairing of the two actual tangent vectors is

```math
\sum_\rho\epsilon_\rho\,\mathrm{tr}(\dot X_v\dot Y_z-\dot Y_v\dot X_z)=\sum_\rho\epsilon_\rho\sum_i v_i(z_i-z_{i-1}).
```

Indeed, initially set all arbitrary coefficients to zero. In the first
trace, multiplication by $x$ at the last box of row $i$ gives $v_i$.
The return by $y$ uses $z_i$ exactly when $d_i-a-1\ge d_{i+\ell+1}$.
In the second trace, multiplication by $x$ at the last box of row
$i+\ell$ goes to column $d_{i+\ell}+a$ in row $i-1$. The return by $y$
uses $v_i$ there, giving $v_i z_{i-1}$. Missing arrows give zero.
Adjoining arbitrary $z_i$ with $c_i\le a$ changes nothing since then
$v_i=v_{i+1}$ by the row relation, with terminal value zero. The
arbitrary $v_i$ also do not affect the pairing since then $u_i=0$.

Isotropy therefore puts all these $u$ in $H$. Taking differences is
invertible. Their dimension is $n_U$ plus the number of axes with
$c_i\le a$. Since the boxes of this type correspond to $b_i\le a < c_i$,
this is exactly $\dim E-n_L$, proving the claim.

Apply the claim to the transposed triple. For a kept row of the original
shape with $d_i>a$, set $j=d_i-a-1$. The transposed opposite arrow in
target row $j$ gives the original coefficient $v_i$. Indeed, if the
source width $d_i$ first occurred in row $i_0$, the transposed source
has width $i_0$, and its target is in column $i_0+\ell$. Transposing
back and multiplying by $y^{i-i_0}$ gives the required arrow. It is
active since $j < d_{i+\ell}$. Summing the differences for a vector $w$
of the transposed annihilator therefore gives

$$ v_i=\epsilon_\rho\sum_{0\le j < d_i-a} w_{\rho j}. $$

The sum is empty when $d_i\le a$. On a kept row every column appearing
in it satisfies $j < d_{i+\ell}$, so this is exactly the signed incidence
matrix of boxes with arm at least $a$ and leg at least $\ell$, restricted
to the kept rows and columns. These vectors exhaust the active
projection of $F$. Its ordinary annihilator inside $E$ is the stated
left annihilator for $M$.

Finally the row vectors of the actual boxes span $E/H$. For a kept
row there is a box of the requested type if $c_i>a$. Otherwise
$c_i\le a$, so the next row is kept and $v_i=v_{i+1}$ for every vector
in $F$. Thus the two row unit vectors agree modulo $H$, with a zero
class at the end of the list if there is no next row. This proves the
greedy prescription for the individual boxes.

## Lean proof status

[**`honeycomb_formula`**](../../../StanleyConj/HoneycombProduct.lean) proves
the binary formula for every triple with Schur coefficient one.
[`honeycomb_formula_of_unique_tableau`](../../../StanleyConj/HoneycombProduct.lean#L169)
accepts the equivalent hypothesis that exactly one LR tableau has shape
$\lambda/\mu$ and content $\nu$. The
[conclusion `Common`](../../../StanleyConj/HoneycombDiagram.lean) says that
the physical diagram has weight zero and gives the norm-cleared Jack
pairing and the Macdonald coefficient. All declarations below are in
`UnionCorr.StanleySmooth.Honeycomb`.

Import `StanleyConj.HoneycombCuts` to use the rule from a given
decomposition. [`Cuts`](../../../StanleyConj/HoneycombCuts.lean) records
horizontal sums, transpositions and diagonal leaves of output size
at most one. It needs no LR data. The leaves have coefficient one.
At each sum the parent coefficient bounds each child's coefficient
by [Gutschwager, *Generalised Stretched Littlewood-Richardson Coefficients*,
v3, Lemma 3.1, p. 4](https://arxiv.org/pdf/0904.4778v3#page=4).
Lean proves this bound by [adding patterns](../../../StanleyConj/SchurLittlewoodRichardson.lean#L139).
The proof first propagates the lower bound of one upwards. It then
propagates equality downwards from the root. Thus just the initial
multiplicity-one hypothesis suffices.

- `Cuts.diagram` reads the labels from rational row spaces.
  `Cuts.counts` proves the two count formulas and `Cuts.common_iff`
  characterizes all common diagrams by these counts.
- `Cuts.diagram_eq` identifies the result with `stanleyDiagram`,
  which uses classical choice of a tree. The theorem
  [`honeycomb_diagram_eq`](../../../StanleyConj/HoneycombProduct.lean)
  proves independence of the cuts and of the square padding. The
  scan order is fixed. A box defines the same linear functional on
  the tangent space for any padding, so each test for an increase
  in span gives the same answer.
- The Lean definitions use noncomputable submodules and dimensions.
  The [Python calculation](#calculation) is separate. The formalization
  concerns binary boundary cuts. The primitive root shortcut and the
  simultaneous interval formula have written proofs.

### How the proof works

The proof uses a common square large enough for both orientations.
The choice in `stanleyDiagram` uses the output size. This adds zero
rows and permits the same ambient space at every node.

- [`tree_exists`](../../../StanleyConj/HoneycombTree.lean) proves that a finite
  calculation exists for every multiplicity-one boundary. It uses Horn
  separation and induction on output size. It does not require the
  construction of a hive in Lean.
- [`armLegCount_lower` and `armLegCount_upper`](../../../StanleyConj/HoneycombDiagram.lean)
  prove the two count formulas for the greedy diagram of any supplied
  tree. [`diagram_rat`](../../../StanleyConj/HoneycombRational.lean) proves that
  using complex coefficients in the comparison preserves every rational
  greedy choice.
- [`geometric_dual`](../../../StanleyConj/HoneycombIncidence.lean) proves the
  signed matrix rule on the actual row relations. For each kept column
  $j$ the [chart calculation](../../../StanleyConj/HoneycombColumn.lean) changes
  multiplication by $x$ from column $j+a$ to column $j$, increasing the row
  by $\ell$. The change of monomial basis contributes commutators to both
  matrices. These terms cancel in the trace form. Only the border term
  in column $j$ contributes to the trace. This gives the transposed row
  coefficient. The Lagrangian property gives the equality of annihilators.
- [`nested`](../../../StanleyConj/HoneycombNesting.lean) proves nesting of the
  calculated spaces by induction together with the shift of the row
  indices when the leg decreases. [`geometric_split`](../../../StanleyConj/HoneycombDegree.lean)
  proves the split equality given nesting and the inclusion from
  separated supports. It sums the dimension inequalities over all legs
  and uses weight zero to identify the total as the output size.
- [`join_tangents`](../../../StanleyConj/HoneycombJoin.lean) forms the
  three disjoint unions over a common reduced affine base. The graph
  equations hold on a dense open, so they hold on the specialization
  to dual numbers. [Translation](../../../StanleyConj/HoneycombTranslate.lean)
  and [row division](../../../StanleyConj/HoneycombPolynomial.lean) put the
  two child supports at zero and one in the required charts.

[`local_polynomial`](../../../StanleyConj/HoneycombLocal.lean) constructs
the prescribed first-order change from the available lower weights.
In a row of child widths $p,q$, write $i+j=a+1$. For a nonzero
prescribed coefficient $u$ we have $i\le p$ and $j\le q$.
[Bézout's identity](../../../StanleyConj/HoneycombBezout.lean) gives the
two local changes simultaneously. Their common row equation is

```math
x^p(x-1)^q y^r-\varepsilon u\,x^{p-i}(x-1)^{q-j}y^{r+\ell}=0,\qquad\varepsilon^2=0.
```

When $u=0$ the second term is omitted. Two [monic divisions](../../../StanleyConj/HoneycombNormal.lean)
give the required weights. On a kept row the correction is already
standard, so its leading coefficient is $u$.

- [`twoCenterLift_holds` and `rowCollision_holds`](../../../StanleyConj/HoneycombProduct.lean)
  prove the lift in [§3](interval_rule.md#3-why-a-sum-gives-intersections-of-flags)
  and the inclusion after [specialization to the monomial point](../../../StanleyConj/HoneycombLimit.lean).
  This completes the split rule. Both product identities use the
  [three published inputs](../../progress/arm_leg_counts.md#transitive-admissions)
  of the smoothness argument. There are no new admissions.

## Calculation

Run `python3 scripts/stanley_honeycomb_pair.py ARM LEG < hive.json`.
The [implementation](../../../scripts/stanley_honeycomb_pair.py) uses the
[hive format](interval_rule.md#1-which-honeycomb-and-which-roots)
or accepts `--tableau`. It assumes multiplicity one. It calls no
interpolation routine and evaluates no further LR coefficient.

For the full physical diagram use the following calls with `scripts`
on the Python path. The keys are triples of side, row and column with
sides numbered 0, 1 and 2 in input, input, output order.

```python
from stanley_honeycomb_pair import diagram
from stanley_honeycomb_hooks import _from_hive

D = diagram(_from_hive(hive))
```

The [exact comparison](../../../scripts/check_stanley_honeycomb_hooks.py) ran
with `sage -python -B scripts/check_stanley_honeycomb_hooks.py 10`.
It covered all 5,241 multiplicity-one inputs through output size ten.
It checked every pair in the output rectangle and the physical diagram
after flipping the output states back. The counts agreed with the
[interpolation calculation](tableau_splits.md) throughout.
The comparison is an exact computational check. The status of the
general Lean argument is given [above](#lean-proof-status).

## Safonkin's product formula

Nikita Safonkin, *Remarks on Stanley's conjecture for Macdonald polynomials*,
[arXiv:2612.37640v1, Theorem 4, p. 4](https://arxiv.org/pdf/2612.37640v1#page=4)
(22 December 2026), announces a product formula for every triple with Schur
coefficient one. The paper cites this repository and says that its results
were obtained independently. Version 1 does not include the proof.

The paper uses English notation and writes $\lambda,\mu,\nu$ for our $\mu,\nu,\lambda$.
We state the theorem in our notation. Let $P_\rho$ be the monic Macdonald
functions, and let $f_{T}$ be the coefficient of $P_\lambda$ in $P_\mu P_\nu$. For a box
$s$ of $\rho$ with arm $a$ and leg $\ell$, put

$$ b_\rho(s)=\frac{1-q^{a}t^{\ell+1}}{1-q^{a+1}t^{\ell}}. $$

This is the lower Macdonald hook of $s$ divided by the upper one. Definition 1
of the paper selects a set of boxes in each partition. We write $A_\mu$, $A_\nu$
and $A_\lambda$ for the sets that the paper calls $\tau(\mu,\nu;\lambda)$,
$\tau(\nu,\mu;\lambda)$ and $\Sigma(\mu,\nu;\lambda)$. Theorem 4 states that

```math
f_{T}=\frac{\prod_{s\in A_\lambda}b_\lambda(s)}{\prod_{s\in A_\mu}b_\mu(s)\,\prod_{s\in A_\nu}b_\nu(s)},\qquad |A_\lambda|=|A_\mu|+|A_\nu|.
```

By Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995),
VI (8.3), p. 352, the integral form $J_\rho$ is $P_\rho$ times the lower hooks of
$\rho$. It is also the dual function $Q_\rho$ times the upper hooks. Hence
$\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}$ is $f_{T}$ times the lower hooks of $\mu$ and $\nu$
and the upper hooks of $\lambda$. Theorem 4 therefore says that the Stanley
diagram with U on the three selected sets and L on all other boxes has
weight zero and that its value is the Macdonald coefficient.

By [`honeycomb_common_iff`](../../../StanleyConj/HoneycombProduct.lean#L149),
a diagram has weight zero and gives both the Jack pairing and the Macdonald
coefficient exactly when, for every arm and leg, it has the same number of
effective lower hooks as $D_T$. The Jack pairing is a limit of the Macdonald
coefficient, so Theorem 4 holds for a triple exactly when the diagram of the
paper has these numbers.

Both rules read the boxes in a fixed order and test whether each box is
linearly independent of the boxes read before it. Here the test is over the
rationals, in the quotient $E_T/H_T$. In the paper it is modulo 2, on integers
defined by signed sums over matchings of the boxes
([Definition 1 and the text before it, pp. 2–3](https://arxiv.org/pdf/2612.37640v1#page=3)).
The paper's order treats the two inputs symmetrically, while the order used
here reads $\mu$ before $\nu$. We have not proved that the two rules give the
same numbers of lower hooks.
