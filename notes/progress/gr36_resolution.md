# Plücker resolution for Gr(3,6)

On `codex/gr36-resolution` from `696deac`, the goal is a minimal free
resolution over the 20-variable complex polynomial ring with six label
weights. This effort owns `StanleyConj/Gr36*.lean`, `tools/*gr36*`,
`notes/gr36*.md` and this note in the gr36-resolution worktree.

Gruson, Sam and Weyman,
[*Moduli of Abelian varieties, Vinberg θ-groups, and free resolutions*,
arXiv:1203.2575v2, §6.3, pp. 30–31](https://arxiv.org/pdf/1203.2575v2#page=30),
give the characteristic-zero partitions and Betti table immediately before
Remark 6.11. The displays give no proof there. Row i and column j mean
shift i + j in homological degree j. The calculation in
`696deac:notes/macdonald_flow_resolution.md`, §§5–7, gives a separate
character comparison.

## Checked in Lean

* `StanleyConj.Gr36Standard` uses `UnionCorr.S6.plT` with unsigned minors.
  `Gr36.mem_coneIdeal_iff` identifies the kernel with the vanishing ideal
  of decomposable three-vectors. `Gr36.standard_independent` uses the
  leading diagonal of each minor. A chain of triples is recovered by
  successively taking the minimum in each row.
* `StanleyConj.Gr36Quadrics` numbers increasing triples from 0 to 19 in
  lexicographic order. `Gr36.pull_quad` proves the 35 straightening
  identities by polynomial arithmetic. Every incomparable product has a
  rule. Each replacement strictly decreases the additive cost whose value
  on one triple is 144 minus the square of its label sum.
* `StanleyConj.Gr36Presentation` proves `Gr36.range_first` and
  `Gr36.first_exact` by straightening and independence, in all degrees.
  `Gr36.quad_weight` and `Gr36.quad_homogeneous` give the six label weights
  and ordinary degree two. `Gr36.first_minimal` proves that every syzygy
  has zero constant terms by taking the coefficients of the 35 bad pairs.
  `Gr36.Starts.onto` and `Gr36.Starts.exact_zero` apply to any reindexing
  of this row in a tower.
* `StanleyConj.Gr36Schreyer` proves `Gr36.Schreyer.earlier_of_relation`,
  `Gr36.Schreyer.exact_of_covers` and `Gr36.Schreyer.Tower.Certificate.exact`.
  For a nonzero relation, a term with largest product lead and largest
  column index among ties must cancel with a contribution from an earlier
  column. A next lead dividing the lcm quotient on the later column
  therefore permits reduction. Well-founded induction proves exactness
  for arbitrary polynomial vectors. The finite tower theorem assumes
  specified leads, relations, pair coverage, distinct final positions
  and zero ranks above the bound.

## Checks and remaining work

`lake build StanleyConj.Gr36Presentation` passed including the other three
modules on Lean 4.34.0-rc2. To audit these results run

```sh
{ sed -e '1s/^import StanleyConj$/import StanleyConj.Gr36Presentation/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in standard_independent mem_coneIdeal_iff pull_quad range_first quad_weight quad_homogeneous first_minimal constantCoeff_quad first_exact Starts.onto Starts.exact_zero Schreyer.earlier_of_relation Schreyer.exact_of_covers Schreyer.Tower.Certificate.exact
do
  printf '#print axioms Gr36.%s\n#sorry_deps Gr36.%s\n' "$name" "$name"
done
} | lake env lean --stdin
```

The audit gave only `propext`, `Classical.choice` and `Quot.sound` and no
transitive admissions. The presentation and generic Schreyer theorem are
proved. The length-ten certificate has yet to be instantiated. The initial
order and column leads are checked below. The higher matrices are open. The passage
to minimal terms and the identification of their graded characters remain
separate proof obligations. No character calculation supplies exactness.

## Starter Gröbner basis

The presentation and general tower results above are at
`dcd514a2ea208cb8cba281efbbdaaf375915a63c`. Import
`StanleyConj.Gr36Order` for the rank-one starter data `Gr36.o`,
`Gr36.g` and `Gr36.l`. The key type `Gr36.Γ` is well founded. Compare
total degrees, then compare the sorted variable lists lexicographically,
with the larger list leading. At equal degrees the first index with
unequal multiplicities has fewer occurrences on the larger side.
Counting all entries other than that index realizes this comparison by
an additive vector with natural entries.

`Gr36.quad_leads` proves that each column has the stated lead.
`Gr36.mem_range_g` identifies the range with the cone ideal in the unique
coordinate. `Gr36.not_standard_of_leads` cancels the largest nonstandard
monomial while preserving any larger standard term. Strict decrease and
standard independence exclude a standard lead. Consequently
`Gr36.quad_groebner` proves that every leading term in the range is
divisible by one of the 35 specified terms.

`lake build StanleyConj.Gr36Order` passed. The audit below gave only the
three standard axioms and no transitive admissions.

```sh
{ sed -e '1s/^import StanleyConj$/import StanleyConj.Gr36Order/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in quad_leads mem_range_g not_standard_of_leads quad_groebner
do
  printf '#print axioms Gr36.%s\n#sorry_deps Gr36.%s\n' "$name" "$name"
done
} | lake env lean --stdin
```

## Pivot cancellation and the resolution target

The starter Gröbner basis is at `6aa7fa76cf5b074f9d1d427d1f3eba0669ea5dae`.
In `StanleyConj.Gr36Cancellation`, the structure
`Gr36.Cancellation.Blocks` specifies pivot row projections q, normalized
pivot column inclusions u, and projections p and inclusions i for the
remaining basis. The normalization q d u = 1 holds over the polynomial
ring. The reduced differential is the Schur complement

```math
p\,(1 - d\,u\,q)\,d\,i.
```

`Gr36.Cancellation.Blocks.lift_cycle` corrects the included cycle by
subtracting the pivot columns with its boundary's selected row values.
The corrected boundary has zero pivot rows and zero retained rows. At
positive levels it is in the outgoing pivot columns, where the next map
is injective. This proves `Gr36.Cancellation.Blocks.exact`. Theorems
`Gr36.Cancellation.Blocks.onto` and `Gr36.Cancellation.Blocks.exact_zero`
give the augmentation. These arguments work over any commutative ring.

`Gr36.Cancellation.Blocks.graded` preserves any specified additive group
grading under homogeneous splittings. Over a polynomial ring over a field,
`Gr36.Cancellation.Blocks.minimal` proves vanishing at the origin when the
rank of each original map there is at most the number of selected pivots.
The pivot identity supplies the opposite bound.

In `StanleyConj.Gr36Resolution`, `Gr36.Resolution.GrusonSamWeyman2013Sec63`
asks for an exact minimal polynomial-linear resolution of the actual cone,
graded by polynomial degree and six label weights. The character in each
homological degree counts semistandard tableaux of the listed shapes.
`Gr36.Resolution.grusonSamWeyman2013_sec_6_3_of_certificate` proves the
implication from `Gr36.Resolution.HasCertificate`. This is a sufficient
condition. Constructing a certificate remains open. It needs the higher
matrices with their leads, relation and coverage tests, a homogeneous
polynomial pivot splitting with the stated residue rank bounds, and a
count of the retained basis by grade. Neither the abstract exactness
theorem nor agreement of numerical ranks proves those inputs.

`lake build StanleyConj.Gr36Resolution` passed, including the cancellation
module. The audit below gave only the three standard axioms and no
transitive admissions.

```sh
{ sed -e '1s/^import StanleyConj$/import StanleyConj.Gr36Resolution/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in Cancellation.Blocks.exact Cancellation.Blocks.onto Cancellation.Blocks.exact_zero Cancellation.Blocks.minimal Cancellation.Blocks.graded Cancellation.graded_of_columns Resolution.grusonSamWeyman2013_sec_6_3_of_certificate
do
  printf '#print axioms Gr36.%s\n#sorry_deps Gr36.%s\n' "$name" "$name"
done
} | lake env lean --stdin
```
