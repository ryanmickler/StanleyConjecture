# The Plücker resolution and the three-corner flow calculation

**13 December 2026.** This note concerns the coordinate ring of the
affine cone over the Grassmannian $\mathrm{Gr}(3,6)$ over $ℂ$, graded
by the six label counts defined in §1.

- **Length bound (§2).** The ring has a free resolution of length at
  most ten over the polynomial ring in the twenty Plücker coordinates,
  graded by the six label counts. Lean proof without hypotheses,
  [`Gr36.cone_free_resolution`](../../../StanleyConj/S6Gr36ConeResolution.lean).
- **Minimal resolution (§3).** An exact computation with
  [`checks/check_gr36_schreyer.py`](../../../checks/check_gr36_schreyer.py)
  constructs the minimal matrices and checks the predicted characters in
  all 1,432 nonzero pairs of homological degree and torus weight. The
  check was run again on 14 December 2026 and gave the recorded output.
- **Lean reduction (§4).** Lean proves that explicit data of the kind
  described in §4 imply the minimal resolution of Gruson, Sam and
  Weyman in torus-character form,
  [`Gr36.Resolution.grusonSamWeyman2013_sec_6_3_of_selection`](../../../StanleyConj/S6Gr36Selection.lean).
  These data have not been constructed or verified in Lean.
- **Comparison with flows (§5).** The minimal characters agree, in each
  homological degree, with those derived from the one-vertex flow
  polytope in
  [the one-vertex resolution, §7](one_vertex_resolution.md#7-deriving-the-minimal-betti-characters-from-the-flows).
  Exact computation.

## 1. The statement and conventions

Gruson, Sam and Weyman,
[*Moduli of Abelian varieties, Vinberg θ-groups, and free resolutions*, arXiv:1203.2575v2, §6.3, pp. 30–31](https://arxiv.org/pdf/1203.2575v2#page=30),
give the Schur modules in characteristic zero and the Betti table for
the smallest nonzero orbit closure in $\bigwedge^3ℂ^6$, in the
displays immediately before Remark 6.11. They state the list without a
proof there. We use their convention for the polynomial ring.

A **label** is an element of the set $0,1,\ldots,5$ of indices of the
basis vectors of $ℂ^6$. Each 3-element set of labels is written as an
increasing triple $a < b < c$. Let $R$ be the polynomial ring over $ℂ$
with one variable for each of the twenty increasing triples, indexed
from 0 in lexicographic order. The variable of $a < b < c$ has the
**content** $e_a+e_b+e_c$ in $ℤ^6$. The content of a monomial is the
sum of the contents of its factors, so its six entries are the label
counts. Send each variable to the corresponding minor of the generic
$3\times6$ matrix whose rows are three vectors in $ℂ^6$. Let $I$ be the
kernel of this map and put $A:=R/I$. The minors are unsigned, before
the sign changes of the two-pivot chart used in
[the ambient theorem, §6](ambient_theorem.md#6-three-corners-and-the-plücker-cone).
The ring, the map and the ideal are
[`Gr36.R`](../../../StanleyConj/S6Gr36Standard.lean),
[`Gr36.pull`](../../../StanleyConj/S6Gr36Standard.lean)
and
[`Gr36.coneIdeal`](../../../StanleyConj/S6Gr36Standard.lean).

A generator of degree $j$ and content $c$ contributes the shifted copy
$R(-j)$ whose basis vector has weight $c$. The six entries of $c$ sum to
$3j$. The differentials preserve the total weight, including these
shifts.

| Homological degree | Internal degree with multiplicity | Raw rank | Minimal rank |
|---|---|---:|---:|
| 0 | 0 × 1 | 1 | 1 |
| 1 | 2 × 35 | 35 | 35 |
| 2 | 3 × 140 | 220 | 140 |
| 3 | 4 × 189 and 5 × 112 | 715 | 301 |
| 4 | 6 × 735 | 1,449 | 735 |
| 5 | 7 × 1,080 | 1,951 | 1,080 |
| 6 | 8 × 735 | 1,778 | 735 |
| 7 | 9 × 112 and 10 × 189 | 1,086 | 301 |
| 8 | 11 × 140 | 427 | 140 |
| 9 | 12 × 35 | 98 | 35 |
| 10 | 14 × 1 | 10 | 1 |

The second column gives the shifts of the minimal resolution. The raw
ranks are those of the calculation in §3. The shorter proof of the
length bound in §2 uses different lists of generators.

## 2. An unconditional resolution in Lean

A product of variables is **standard** if its triples form a chain in
the componentwise order. Order the entries of the generic matrix first
by vector and then by label. Then the diagonal product is the leading
term of each minor. A standard product can be recovered from its three
sorted rows, so the leading terms prove that the standard products are
linearly independent modulo $I$. The
[35 straightening identities](../../../StanleyConj/S6Gr36Quadrics.lean)
are checked by expansion of determinants. They express the product of
each incomparable pair as a combination of standard products.
Straightening proves that these 35 quadrics generate $I$. Comparing the
coefficients of the incomparable pairs in degree two shows that every
coefficient in a polynomial relation among the 35 generators vanishes
at the origin. This proves minimality at the first step,
[`Gr36.first_minimal`](../../../StanleyConj/S6Gr36Presentation.lean).

On $R$, compare monomials first by degree and then by the sorted list
of variable indices, lexicographically, with the larger list leading.
In the module order induced by columns $g_i$, compare the products with
the leading terms of the columns, and break ties in favour of the later
column. The [Gröbner basis proof](../../../StanleyConj/S6Gr36Order.lean)
reduces the largest nonstandard term while preserving any larger
standard term. Linear independence of the standard products rules out a
standard leading term in $I$.

Suppose that columns $i < j$ have their leading terms in the same
position, with monomials $m_i$ and $m_j$. Put
$L:=\mathrm{lcm}(m_i,m_j)$. The required leading term in the next
module is

```math
e_j\,L/m_j.
```

Multiply the two columns to a common leading term and cancel the
leading coefficients. Homogeneous division of their difference uses
only products below $L$ in that position. Subtracting the result of
the division gives a relation with the stated leading term. This is
[`Gr36.Schreyer.IsGroebnerBasis.lift_pair`](../../../StanleyConj/Gr36Lift.lean).
Conversely, in a nonzero relation the largest product must cancel.
Another summand attains the same product with an earlier index, so the
leading term of the relation is divisible by one of these leading terms
of pairs. It is therefore enough to select a list of leading terms that
divides all of them. Division proves exactness on arbitrary polynomial
vectors. Distinct leading positions at the last step imply
injectivity.

The 35 generators are ordered by
[the slot table](../../../StanleyConj/Gr36Slots.lean). For each later
column $j$, at most ten earlier columns are selected. The first finite
check states that every pair with later index $j$ has a selected
divisor after taking the quotient by the least common multiple. In
every row that uses slot 9, the pair of slots 8 and 9 is redundant. The
second finite check states that slot 7 gives a divisor, using the
original $j$ as a common factor. The
[frame proof](../../../StanleyConj/Gr36LeadingTerms.lean) translates these
containments to three successive modules. Each position of the third
differential has at most eight leading terms. From that step on, all
pairs are used. A group of at most $r$ leading terms in one position
gives at most $r-1$ leading terms in any position of the next module,
since the later index of the pair is excluded. Thus two steps followed by at most
eight more give the bound of ten.

[`Gr36.cone_free_resolution`](../../../StanleyConj/S6Gr36ConeResolution.lean)
proves that the augmentation is surjective, that the sequence is exact
at the term of rank one, that the first map is homogeneous, and that
nine further finite free steps resolve its kernel. The recursive
definition
[`Gr36.Schreyer.FreeSteps`](../../../StanleyConj/Gr36FreeSteps.lean)
requires each image to equal the whole preceding kernel and the last
kernel to vanish. Zero ranks are allowed. This proof uses no
precomputed polynomial matrices beyond the first map. It does not
address the minimality or the ranks of the nine further modules.

## 3. Exact computation of the minimal matrices

Run the [checker](../../../checks/check_gr36_schreyer.py) from the root
of the repository.

```sh
python3 -B checks/check_gr36_schreyer.py --flows --dump /private/tmp/gr36-selection.json
```

The optional dump path must not exist. Omit `--dump` for a check in
memory. The checker reconstructs the quadrics from generic minors,
compares all 35 signed expansions with the table in Lean and keeps the
original lexicographic indexing. At each step it chooses only the
minimal monomial generators of the leading terms of pairs. It lifts
each of them by polynomial division and then verifies the result
independently of the choices made in the division. Every column has its
specified monic leading term. Consecutive polynomial matrices multiply
to zero. Every leading term of a pair has a divisor in the next list.
The tenth matrix has ten columns with distinct leading positions. The
argument of §2 then proves exactness. All raw entries are integers and
all leading coefficients are one.

Write $d_i:F_i\to F_{i-1}$ for these maps, with $F_0=R$. To remove an
entry that is a unit, clear its row by column operations and its column
by row operations. In each neighbouring differential the change of
basis affects only the row or column that is deleted. The chain
identities make the deleted pair a direct summand with invertible
differential. The script performs these operations in exact arithmetic.
After cancellation it checks homogeneity, the consecutive products and
the absence of constant entries. It removes 2,133 pairs from 7,770
generators, leaving 3,504. All pivots are units over $ℤ[1/6]$.

The same choices can be verified simultaneously. In each free term,
partition the original indices into incoming pivot rows, outgoing pivot
columns and retained indices. For a map $d$, let $\rho$ read its pivot
rows and let $\gamma$ include its pivot columns. The corresponding
shifts are equal. At the origin the matrix of $\rho d\gamma$ is block
diagonal by ordinary degree. The script checks the twenty nonempty
diagonal blocks of all the maps, on the **original** entries. Their
determinants are nonzero modulo five, hence nonzero over $ℂ$. The full
polynomial determinant is homogeneous of degree zero, because the
shifts are equal. It is therefore the same nonzero scalar. Let $\pi$ be
the projection to the retained rows and $\iota$ the inclusion of the
retained columns. With the normalized pivot inclusion $\upsilon$, the
reduced map is

$$ \upsilon:=\gamma(\rho d\gamma)^{-1},\qquad d_{\mathrm{red}}:=\pi(1-d\upsilon\rho)d\iota. $$

The coordinate lists are disjoint in each term. The projection after
clearing rows maps cycles to cycles, and a reduced cycle lifts by
subtracting its pivot component. Both descriptions give graded minimal
resolutions. No identity between the matrices in different bases is
needed.

The dump contains `variables`, `schreyer` and `minimal`. A matrix is a
list of columns. A term is `[row, sorted variables, numerator, denominator]`.
The first term of each raw column is its leading term. The object
`selection` records all shifts and the three lists `row`, `col` and
`keep`. Its index $n$ refers to $F_n$ for rows and retained indices,
and to $F_{n+1}$ for pivot columns. Each entry of `minors` records the
index $i$ of the differential, starting at 1, the internal degree, the
rows, the columns and the determinant modulo five. The entries `linear`
and `expressions` give the 140 linear columns of the second map and the
587 terms that express the 80 redundant quadratic columns in them.

**Recorded output (14 December 2026, without `--dump`).** The raw ranks
in homological degrees 1 to 10 are 35, 220, 715, 1,449, 1,951, 1,778,
1,086, 427, 98 and 10, for 7,770 generators including $F_0$. The
checker finds 2,133 disjoint pivot pairs, agreement with the Lean table
for all 35 quadrics, the minimal ranks in the last column of the table
of §1 (3,504 generators), the shifts of the second column, and
agreement with the Schur characters and with the flow characters in all
1,432 pairs. In characteristic two the minimal ranks are

$$ (1,35,141,302,735,1080,735,302,141,35,1), $$

and in characteristic three they are

$$ (1,35,140,321,756,1082,756,321,140,35,1). $$

## 4. The precise remaining Lean obligation

The input type
[`Gr36.Resolution.Selection`](../../../StanleyConj/S6Gr36Selection.lean)
specifies the raw graded tower of polynomial matrices, the first row,
the leading terms, the tests for relations and for coverage of pairs,
the final positions, the coordinate lists of §3, a full minor at each
pivot block, and the character of the retained basis. A minor of full
size can be given by the identity selection and the full integral
block over the residue field. Its determinant is the product of the
determinants in its ordinary degrees.

[`Gr36.Resolution.Selection.certificate`](../../../StanleyConj/S6Gr36Selection.lean)
constructs the polynomial inclusions by the
[homogeneous inverse theorem](../../../StanleyConj/Gr36Pivots.lean) and
proves all the identities for
[pivot cancellation](../../../StanleyConj/Gr36Cancellation.lean).
[`Gr36.Resolution.grusonSamWeyman2013_sec_6_3_of_selection`](../../../StanleyConj/S6Gr36Selection.lean)
deduces the graded torus statement
[`Gr36.Resolution.grusonSamWeyman2013_sec_6_3_minimal_resolution`](../../../StanleyConj/S6Gr36Resolution.lean).
That statement asserts a minimal graded free resolution with the
listed torus characters and does not assert equivariance under
$\mathrm{GL}_6$. Minimality follows because consecutive terms have
disjoint ordinary degrees, which uses the Schur shapes themselves: a
nonzero constant entry would require equal degrees. No upper bound on
ranks and no polynomial inverse is an input to this theorem.

There is a second deduction, about dimensions. For a resolution
evaluated at the origin, write $s_{ij}$ for the dimension in
homological degree $i$ and internal degree $j$, $r_{ij}$ for the rank
of the outgoing map, and $b_{ij}$ for the dimension of the homology.
Then

$$ s_{ij}=b_{ij}+r_{ij}+r_{i+1,j}. $$

The twenty nonzero minors give lower bounds for the ranks. Subtracting
these bounds on the right side leaves the Betti table in characteristic
zero. For each adjacent pair, at least one of the two remaining
dimensions is zero, so neither of the incident ranks can increase. This
forces every bound to be exact. Each internal degree has at most one
remaining homological degree, so the signed sum determines each weight.
[`Gr36.Betti.grusonSamWeyman2013_sec_6_3_of_minors`](../../../StanleyConj/Gr36Minors.lean)
proves this implication for a complex of vector spaces with the given
dimensions, weight strands and signed character. This argument alone
does not establish exactness over $R$.

The Lean proof does **not** construct a `Gr36.Resolution.Selection`
from the dump. That still requires verifying the sparse polynomial
tables, the tests of leading terms, the partitions of coordinates, the
minors and the counts of the retained tableaux. The proof in §2 uses a
different order, so its exactness cannot be used as the exactness of
the particular matrices of §3.

## 5. Character comparison with the polytope

The calculation of §3 determines the weights of the minimal basis
directly from the polynomial matrices. In each homological degree the
checker compares the whole multiset with counts of semistandard
tableaux for the partitions in the list of Gruson, Sam and Weyman cited
in §1. The computation uses interlacing partitions. These weights are
the torus characters of Tor, because every differential vanishes after
the reduced complex is tensored with the residue field. In
characteristic zero the classification of polynomial representations
of $\mathrm{GL}_6$ by their characters identifies the Schur
decomposition. The polynomial quotient is equivariant through the
exterior powers. This note does not claim that the particular monomial
bases are equivariant, and this identification of representations is
not formalized.

For the three-corner triple $T=((2,1),(2,1);(3,2,1))$, the
[one-vertex construction](one_vertex_resolution.md) gives a different
calculation. Its
[implementation](../../../checks/check_flow_plucker_resolution.py) sums
26,732 projected flows in 328 margins, in 34 orbits. It uses the bounds
for the six labels, excludes the two ambiguous one-dimensional
characters and reads the remaining characters from the Euler sum. The
`--flows` comparison of the present checker agrees with it in all 1,432
pairs, with multiplicities. This is a comparison in each homological
degree. It constructs neither a chain map between the two complexes nor
a minimal basis labelled by flows.

Finally, the integral raw resolution remains exact after reduction
modulo a prime, because the monic leading terms, the coverage of pairs
and the relations remain valid. Diagonal independence and straightening
still identify the quotient in every characteristic. In characteristics
greater than three the same sequence of pivots is valid over the field.
In characteristics two and three the checker reduces the original
constant matrices and computes their ranks separately. The resulting
graded tables, whose ranks are recorded at the end of §3, agree with
Gruson, Sam and Weyman,
[Remark 6.11, p. 31](https://arxiv.org/pdf/1203.2575v2#page=31). The
statements in small characteristic are exact computations.
