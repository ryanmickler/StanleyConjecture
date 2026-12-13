# The Plücker resolution and the three-corner flow calculation

**13 December 2026.** Over the complex numbers, the affine cone over
Gr(3,6) has a polynomial free resolution of length at most ten, graded
by the six label counts. This is an unconditional Lean theorem. A
separate exact computation constructs the minimal matrices and checks
the predicted characters in all 1,432 nonzero pairs of homological degree
and torus weight. Lean proves the implication from the explicit data
described in §4. The data themselves still have to be verified in Lean.

## 1. The statement and conventions

Gruson, Sam and Weyman, [*Moduli of Abelian varieties, Vinberg θ-groups,
and free resolutions*, arXiv:1203.2575v2, §6.3, pp. 30–31](https://arxiv.org/pdf/1203.2575v2#page=30),
give the characteristic-zero Schur modules and Betti table for the
smallest nonzero orbit closure in $\bigwedge^3\mathbb C^6$ immediately
before Remark 6.11. They give the list without a proof there. We use
their convention for the polynomial ring. Each variable has the three
positive weights of its increasing triple.

Let R be the polynomial ring on the twenty increasing triples, indexed
from 0 in lexicographic order. Send each variable to the corresponding
minor of the generic matrix of three vectors in six coordinates. Write
I for the kernel and A for R/I. We work with unsigned minors, before the
sign changes of the two-pivot chart. The ring, morphism and ideal are
`Gr36.R`, `Gr36.pull` and `Gr36.coneIdeal` in
[the standard monomial module](../StanleyConj/S6Gr36Standard.lean).
A generator of degree j and content c contributes the shifted copy
$R(-j)$ with its basis vector of weight c. The six entries of c sum to
3j. The differential preserves total weight including these shifts.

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

The shifts in the second column refer to the minimal terms. The raw
ranks refer to the calculation of §3. The shorter proof of the length
bound in §2 uses different lists of generators.

## 2. An unconditional resolution in Lean

A product of triples is standard if they form a chain in the componentwise
order. Ordering the entries of the generic matrix by vector, then label,
makes the diagonal product the leading term of each minor. A standard
product can be recovered from its three sorted rows. The leading terms
therefore prove linear independence. The [35 straightening identities](../StanleyConj/S6Gr36Quadrics.lean)
are checked by determinant expansion. They express each incomparable
pair as a combination of standard products. Straightening proves
generation of I. Comparing the degree-two coefficients of the incomparable
pairs shows that every coefficient in a polynomial relation among the 35
generators vanishes at the origin. This proves minimality at the first step.

On R compare degree first, then the sorted list of variable indices
lexicographically, taking the larger list to lead. In a module order induced
by columns $g_i$, compare the products with the leading terms of the
columns. Break ties in favor of the later column. The
[Gröbner basis proof](../StanleyConj/S6Gr36Order.lean) reduces the
largest nonstandard term while preserving any larger standard term.
Independence rules out a standard lead in I.

Suppose columns i and j with $i < j$ lead in the same position with
monomials $m_i,m_j$. Put $L:=\mathrm{lcm}(m_i,m_j)$. The required lead
in the next module is

$$ e_j L/m_j. $$

Multiply the two columns to a common lead and cancel the leading
coefficients. Homogeneous division of their difference uses only
products below L in that position. Subtracting this expression gives
a genuine relation with the stated lead. This is
`Gr36.Schreyer.IsBasis.lift_pair` in [the lifting proof](../StanleyConj/Gr36Lift.lean).
Conversely, in a nonzero relation the largest product has to cancel.
Another summand attains the same product with an earlier index, so
the lead of the relation is divisible by one of these pair leads.
It is enough to select a list that divides all of them. Division proves
exactness on arbitrary polynomial vectors. Distinct leading positions
at the top imply injectivity.

We order the 35 generators using [the slot table](../StanleyConj/Gr36Slots.lean).
For each later column j we select at most ten earlier columns. The
first finite check says that every pair with later index j has a
selected divisor after taking the lcm quotient. In every row using
slot 9 the pair of slots 8 and 9 is redundant. The second finite check
says that slot 7 gives a divisor, using the original j as a common
factor. The [frame proof](../StanleyConj/Gr36Frame.lean) translates
these containments to three successive modules. Each position of
the third differential has at most eight leads. From here all pairs
suffice. A group of at most r leads gives at most $r-1$ over any next
position, since its later index is excluded. Thus two steps followed
by at most eight give the bound.

`Gr36.cone_free_resolution` in [the cone module](../StanleyConj/S6Gr36ConeResolution.lean)
proves surjectivity of the augmentation, exactness at the rank-one term,
homogeneity of the first map, and nine further finite free steps resolving
its kernel. The recursive definition [`Gr36.Schreyer.FreeSteps`](../StanleyConj/Gr36FreeSteps.lean)
specifies equality of each image with the entire preceding kernel and
requires the last kernel to vanish. Zero ranks are allowed. This proof
uses no precomputed polynomial matrices above the first map.

## 3. Exact computation of the minimal matrices

Run the [checker](../tools/check_gr36_schreyer.py) from the repository root.

```sh
python3 -B tools/check_gr36_schreyer.py --flows --dump /private/tmp/gr36-selection.json
```

The optional dump path must be new. Omit `--dump` for an in-memory check.
The checker reconstructs the quadrics from generic minors, compares all
35 signed expansions with Lean's table and retains the original
lexicographic indexing. At each step it chooses just the minimal
monomial generators of the pair leads. It lifts each by polynomial
division and then verifies the result independently of the division
choices. Every column has its specified monic lead. Consecutive
polynomial matrices multiply to zero. Every pair lead has a divisor
on the next list. The tenth matrix has ten columns with distinct
leading positions. The argument of §2 proves exactness. All raw entries
are integral and all leading coefficients are one.

Write $d_i:F_i\to F_{i-1}$ for these maps, with $F_0=R$. To remove a
unit entry, clear its row by column operations and its column by row
operations. In each neighboring differential the change of basis
affects only the row or column that is deleted. The chain identities
make the deleted pair a direct summand with invertible differential.
The script performs these operations in exact arithmetic and checks
homogeneity, consecutive products and the absence of constant entries
after cancellation. It removes 2,133 pairs from 7,770 generators,
leaving 3,504. All pivots are units over $\mathbb Z[1/6]$.

The same choices can be verified simultaneously. In each free term
partition the original indices into incoming pivot rows, outgoing
pivot columns and retained indices. For a map d let q read its pivot
rows and let j include its pivot columns. The corresponding shifts
match. At the origin the matrix of qdj is block diagonal by ordinary
degree. The script checks the twenty nonempty diagonal blocks across
all maps on the **original** entries. Their determinants are nonzero
modulo five, hence nonzero over the complex numbers. The full polynomial
determinant is homogeneous of degree zero by equality of the shifts.
It is therefore the same nonzero scalar. Writing u for the normalized
pivot inclusion, p for projection to retained rows and i for inclusion
of retained columns, the reduced map is

$$ u:=j(qdj)^{-1},\qquad d_{\mathrm{red}}:=p(1-duq)di. $$

The coordinate lists are disjoint in each term. The projection after
clearing rows maps cycles to cycles, and a reduced cycle lifts by
subtracting its pivot component. The two descriptions both give
graded minimal resolutions. No identity of the matrices in different
bases is needed.

The dump contains `variables`, `schreyer` and `minimal`. A matrix is a
list of columns. A term is `[row, sorted variables, numerator, denominator]`.
The first term of each raw column is its lead. The object `selection`
records all shifts and the three lists `row`, `col` and `keep`. Its
index n refers to $F_n$ for rows and retained indices and to $F_{n+1}$
for pivot columns. Each entry of `minors` records the differential
index i starting at 1, internal degree, rows, columns and determinant
modulo five. The entries `linear` and `expressions` give the 140 linear
columns of the second map and 587 terms expressing the 80 redundant
quadratic columns in them.

## 4. The precise remaining Lean obligation

[`Gr36.Resolution.Selection`](../StanleyConj/S6Gr36Selection.lean)
is the input type. It specifies the raw graded polynomial tower, the first
row, leading terms, relation and coverage tests, terminal positions, the
coordinate lists above, a full minor at each pivot block, and the character
of the retained basis. A full-size minor can be witnessed with the identity
selection and the full integral residue block. Its determinant is the
product of the determinants in its ordinary degrees.

`Gr36.Resolution.Selection.certificate` constructs the polynomial
inclusions by the [homogeneous inverse theorem](../StanleyConj/Gr36Pivots.lean)
and proves all the identities for [pivot cancellation](../StanleyConj/Gr36Cancellation.lean).
The theorem `Gr36.Resolution.grusonSamWeyman2013_sec_6_3_of_selection`
deduces the [graded torus statement](../StanleyConj/S6Gr36Resolution.lean).
Minimality follows because consecutive terms have disjoint ordinary
degrees. This uses the Schur shapes themselves. A nonzero constant
entry would require equal degrees. No rank upper bound or polynomial
inverse is an input to this theorem.

There is a second numerical deduction. For a resolution evaluated at
the origin, write $s_{ij}$ for the size in homological degree i and
internal degree j, $r_{ij}$ for the rank of the outgoing map, and
$b_{ij}$ for the homology dimension. Then

$$ s_{ij}=b_{ij}+r_{ij}+r_{i+1,j}. $$

The twenty nonzero minors give lower bounds for the ranks. Subtracting
the bounds on the right leaves the characteristic-zero Betti table.
For each adjacent pair, at least one of its remaining dimensions is
zero. Consequently neither of its incident ranks can increase. This
forces every bound to be exact. Each internal degree has at most one
remaining homological degree, so the signed sum determines each weight.
[`Gr36.Betti.grusonSamWeyman2013_sec_6_3_of_minors`](../StanleyConj/Gr36Minors.lean)
proves this implication for a complex of vector spaces with the given
sizes, weight strands and signed character. This argument alone does
not establish exactness over R.

The current Lean proof does **not** construct a `Selection` from the
dump. It still has to verify the sparse polynomial tables, lead tests,
coordinate partitions, minors and retained tableau counts. The proof
in §2 uses a different order, so its exactness cannot be used as the
exactness of the particular matrices in §3.

## 5. Character comparison with the polytope

The calculation of §3 determines the minimal basis weights directly
from the polynomial matrices. In each homological degree the checker
compares the whole multiset with semistandard tableau counts for the
partitions in §1's reference. The computation uses interlacing
partitions. These are torus characters of Tor because every differential
vanishes after tensoring the reduced complex with the residue field.
In characteristic zero the usual character classification of polynomial
representations of $\mathrm{GL}_6$ identifies their Schur decomposition.
The polynomial quotient is equivariant by exterior powers. We do not
claim equivariance of the particular monomial bases or formalize this
representation-theoretic identification.

For the three-corner triple $T=((2,1),(2,1);(3,2,1))$, the
[one-vertex construction](macdonald_flow_resolution.md) gives a
different calculation. Its [implementation](../tools/check_flow_plucker_resolution.py)
sums 26,732 projected flows in 328 margins, with 34 orbits. It uses
the bounds for the six labels, excludes the ambiguous determinant
summands and reads the remaining characters from the Euler sum.
The `--flows` comparison agrees in all 1,432 pairs, with multiplicities.
This is a comparison in each homological degree. It does not construct
a chain map between the two complexes or a flow-labelled minimal basis.

Finally, the integral raw resolution remains exact after reduction
because the monic leading terms, pair coverage and relations remain
valid. Diagonal independence and straightening still identify the
quotient in every characteristic. In characteristics greater than three
the same pivot sequence is valid over the field. In characteristics
two and three the checker reduces the original constant matrices and
computes their ranks separately. The resulting graded tables agree with
Gruson, Sam and Weyman, [Remark 6.11, p. 31](https://arxiv.org/pdf/1203.2575v2#page=31).
The small-characteristic statements here are exact computations.
