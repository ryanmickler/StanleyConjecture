# Record of the Plücker resolution effort for Gr(3,6)

This note records a separate effort on the local branch
`codex/gr36-resolution`. Starting from `696deac`, it made four commits on
13 December 2026, from `dcd514a` to the handoff commit `97d93b7`. It
formalized the presentation of the affine cone over the Grassmannian
Gr(3,6) and general results on Schreyer towers and pivot cancellation, as
preparation for a Lean proof of its minimal free resolution. For each stage the note gives the Lean results,
the commit, the verification commands and their outcomes.

The results were later integrated into `codex/macdonald-flow-polytope`.
The integration and the later Lean results are recorded in
[construction_record.md, §9](construction_record.md#9-the-plücker-resolution-of-gr36),
and the mathematical account is in [plucker_resolution.md](plucker_resolution.md).
The current status of the effort is in [progress.md](progress.md).

## Module names

During the integration the five modules that use `UnionCorr.S6` received
the prefix `S6Gr36`. The commands below are recorded as they were run on
`codex/gr36-resolution`. To repeat them in this checkout, replace each
module name by its current name.

| Name on `codex/gr36-resolution` | Current module |
|---|---|
| `StanleyConj.Gr36Standard` | [`StanleyConj.S6Gr36Standard`](../../../StanleyConj/S6Gr36Standard.lean) |
| `StanleyConj.Gr36Quadrics` | [`StanleyConj.S6Gr36Quadrics`](../../../StanleyConj/S6Gr36Quadrics.lean) |
| `StanleyConj.Gr36Presentation` | [`StanleyConj.S6Gr36Presentation`](../../../StanleyConj/S6Gr36Presentation.lean) |
| `StanleyConj.Gr36Order` | [`StanleyConj.S6Gr36Order`](../../../StanleyConj/S6Gr36Order.lean) |
| `StanleyConj.Gr36Resolution` | [`StanleyConj.S6Gr36Resolution`](../../../StanleyConj/S6Gr36Resolution.lean) |
| `StanleyConj.Gr36Schreyer` | [`StanleyConj.Gr36Schreyer`](../../../StanleyConj/Gr36Schreyer.lean) |
| `StanleyConj.Gr36Cancellation` | [`StanleyConj.Gr36Cancellation`](../../../StanleyConj/Gr36Cancellation.lean) |
| `StanleyConj.Gr36Pivots` | [`StanleyConj.Gr36Pivots`](../../../StanleyConj/Gr36Pivots.lean) |

On that branch the effort owned `StanleyConj/Gr36*.lean`, the check
scripts matching `tools/*gr36*`, the notes matching `notes/gr36*.md` and
this record, then at `notes/progress/gr36_resolution.md`. The check script
is now [checks/check_gr36_schreyer.py](../../../checks/check_gr36_schreyer.py).

## The problem

Let R be the polynomial ring over ℂ in twenty variables, one for each
increasing triple of labels in $`\{0,\ldots,5\}`$. The variables are numbered
0 to 19 in lexicographic order of the triples. The variable of a triple has
ordinary degree one and a weight in $ℤ^6$ that counts its three labels. The
**cone ideal** I is the kernel of the ring map sending each variable to the
corresponding unsigned maximal minor of the generic three by six matrix.
Its zero set is the affine cone over Gr(3,6) in the Plücker embedding. A
**standard product** is a product of variables whose triples form a chain
in the componentwise order. The goal was a minimal free resolution of R/I
graded by ordinary degree and the six label weights.

Gruson, Sam and Weyman,
[*Moduli of Abelian varieties, Vinberg θ-groups, and free resolutions*,
arXiv:1203.2575v2, §6.3, pp. 30–31](https://arxiv.org/pdf/1203.2575v2#page=30),
list the Schur functors of the terms and the Betti table in characteristic
zero, immediately before Remark 6.11. They give no proof of the list there.
In their Betti table the entry in row i and column j is the number of
generators of homological degree j and internal degree i + j. The
three-corner flow calculation in
[one_vertex_resolution.md, §§5–7](one_vertex_resolution.md#5-the-second-rank-condition-and-the-correction)
gives a separate comparison of characters.

## 1. Presentation and the Schreyer criterion

The results of this section are at `dcd514a2ea208cb8cba281efbbdaaf375915a63c`.

* [Gr36Standard](../../../StanleyConj/S6Gr36Standard.lean) uses the
  unsigned minors `UnionCorr.S6.plT`.
  [`Gr36.mem_coneIdeal_iff`](../../../StanleyConj/S6Gr36Standard.lean)
  identifies I with the ideal of polynomials vanishing on all
  decomposable three-vectors.
  [`Gr36.standard_independent`](../../../StanleyConj/S6Gr36Standard.lean)
  proves that standard products are linearly independent modulo I. Order
  the entries of the generic matrix by vector, then by label. The leading
  term of each minor is then its diagonal term, and a standard product is
  recovered from its leading term by taking the minimum label in each row
  successively.
* [Gr36Quadrics](../../../StanleyConj/S6Gr36Quadrics.lean) numbers the
  increasing triples from 0 to 19 in lexicographic order.
  [`Gr36.pull_quad`](../../../StanleyConj/S6Gr36Quadrics.lean) proves the
  35 straightening identities by polynomial arithmetic. Each identity
  writes the product of an incomparable pair of triples as a combination
  of standard products, and every incomparable pair has one. Define the
  cost of a triple as 144 minus the square of its label sum, and extend it
  additively to monomials. Each replacement strictly decreases the cost.
* [Gr36Presentation](../../../StanleyConj/S6Gr36Presentation.lean) proves
  [`Gr36.range_first`](../../../StanleyConj/S6Gr36Presentation.lean) and
  [`Gr36.first_exact`](../../../StanleyConj/S6Gr36Presentation.lean): the
  35 quadrics generate I in all degrees. The proof uses straightening and
  independence. [`Gr36.quad_weight`](../../../StanleyConj/S6Gr36Presentation.lean)
  and [`Gr36.quad_homogeneous`](../../../StanleyConj/S6Gr36Presentation.lean)
  give their six label weights and ordinary degree two.
  [`Gr36.first_minimal`](../../../StanleyConj/S6Gr36Presentation.lean)
  proves that every relation among the 35 quadrics has coefficients with
  zero constant term, by comparing the coefficients of the 35 incomparable
  pairs. Thus the quadrics are minimal generators.
  [`Gr36.Starts.onto`](../../../StanleyConj/S6Gr36Presentation.lean) and
  [`Gr36.Starts.exact_zero`](../../../StanleyConj/S6Gr36Presentation.lean)
  apply to any reindexing of this row of quadrics as the first map of a
  tower.
* [Gr36Schreyer](../../../StanleyConj/Gr36Schreyer.lean) proves
  [`Gr36.Schreyer.earlier_of_relation`](../../../StanleyConj/Gr36Schreyer.lean),
  [`Gr36.Schreyer.exact_of_covers`](../../../StanleyConj/Gr36Schreyer.lean)
  and [`Gr36.Schreyer.Tower.Certificate.exact`](../../../StanleyConj/Gr36Schreyer.lean).
  Let x be a nonzero relation among columns with specified leading terms.
  Among the terms of x with the largest product lead, take one on the
  column of largest index. It cancels with a contribution from an earlier
  column. Hence the lcm of the two leads divided by the lead of the later
  column divides the coefficient on that column. If the next list of leads
  contains a divisor of this quotient, the relation can be reduced.
  Well-founded induction then proves exactness on arbitrary polynomial
  vectors. The finite tower theorem assumes specified leads, relations,
  coverage of all pairs of leads, distinct final positions and zero ranks
  above the length bound.

### Checks

`lake build StanleyConj.Gr36Presentation`, which also builds the other
three modules, passed on Lean 4.34.0-rc2. The audit command was

```sh
{ sed -e '1s/^import StanleyConj$/import StanleyConj.Gr36Presentation/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in standard_independent mem_coneIdeal_iff pull_quad range_first quad_weight quad_homogeneous first_minimal constantCoeff_quad first_exact Starts.onto Starts.exact_zero Schreyer.earlier_of_relation Schreyer.exact_of_covers Schreyer.Tower.Certificate.exact
do
  printf '#print axioms Gr36.%s\n#sorry_deps Gr36.%s\n' "$name" "$name"
done
} | lake env lean --stdin
```

It reported only `propext`, `Classical.choice` and `Quot.sound` and no
transitive admissions.

### Status at this commit

The presentation and the general Schreyer theorem were proved. A
certificate for a tower of length ten had yet to be instantiated. The
initial order and the column leads are checked in §2. The higher matrices
were open. The passage to minimal terms and the identification of their
graded characters were separate proof obligations. A calculation of
characters does not prove exactness.

## 2. Starting Gröbner basis

The results of this section are at
`6aa7fa76cf5b074f9d1d427d1f3eba0669ea5dae`.

[Gr36Order](../../../StanleyConj/S6Gr36Order.lean) defines the term order
[`Gr36.quadOrder`](../../../StanleyConj/S6Gr36Order.lean) on a free module of rank
one, the 35 quadric columns [`Gr36.quadColumn`](../../../StanleyConj/S6Gr36Order.lean)
and their proposed leading terms [`Gr36.quadLead`](../../../StanleyConj/S6Gr36Order.lean).
Its key type `Gr36.Γ` is well founded. The order compares total degrees
first, then the sorted lists of variable indices lexicographically, the
larger list leading. At equal degree, the monomial with fewer occurrences
at the first index of unequal multiplicity is larger. Counting, for each
index, the entries other than that index turns this comparison into a
lexicographic comparison of additive vectors with natural entries.

[`Gr36.quad_leads`](../../../StanleyConj/S6Gr36Order.lean) proves that each
column has its stated lead.
[`Gr36.mem_range_g`](../../../StanleyConj/S6Gr36Order.lean) identifies the
range of the columns with I in the unique coordinate.
[`Gr36.not_standard_of_leads`](../../../StanleyConj/S6Gr36Order.lean)
cancels the largest nonstandard monomial and keeps any larger standard
term. Strict decrease and independence of standard products exclude a
standard leading term. Hence
[`Gr36.quad_groebner`](../../../StanleyConj/S6Gr36Order.lean) proves that
every leading term of an element of the range is divisible by one of the
35 specified leading terms. The 35 quadrics are a Gröbner basis of I for
this order.

`lake build StanleyConj.Gr36Order` passed. The audit below reported only
the three standard axioms and no transitive admissions.

```sh
{ sed -e '1s/^import StanleyConj$/import StanleyConj.Gr36Order/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in quad_leads mem_range_g not_standard_of_leads quad_groebner
do
  printf '#print axioms Gr36.%s\n#sorry_deps Gr36.%s\n' "$name" "$name"
done
} | lake env lean --stdin
```

## 3. Pivot cancellation and the statement to be proved

The results of this section are at
`a0a1b011426a0c534523cd3cd3e3e482b5046e6d`.

In [Gr36Cancellation](../../../StanleyConj/Gr36Cancellation.lean) the
structure [`Gr36.Cancellation.Blocks`](../../../StanleyConj/Gr36Cancellation.lean)
specifies, for each map d of a complex, projections q to the pivot rows,
normalized inclusions u of the pivot columns, and projections p and
inclusions i for the remaining basis. The normalization $qdu=1$ holds over
the polynomial ring. The reduced differential is the Schur complement

```math
p\,(1 - d\,u\,q)\,d\,i.
```

[`Gr36.Cancellation.Blocks.lift_cycle`](../../../StanleyConj/Gr36Cancellation.lean)
corrects an included cycle by subtracting the pivot columns weighted by
the values of its boundary on the selected rows. The corrected boundary
vanishes on the pivot rows and on the retained rows. In positive
homological degree it lies in the span of the outgoing pivot columns, on
which the next map is injective. This proves
[`Gr36.Cancellation.Blocks.exact`](../../../StanleyConj/Gr36Cancellation.lean).
[`Gr36.Cancellation.Blocks.onto`](../../../StanleyConj/Gr36Cancellation.lean)
and [`Gr36.Cancellation.Blocks.exact_zero`](../../../StanleyConj/Gr36Cancellation.lean)
give the augmentation. These arguments hold over any commutative ring.

[`Gr36.Cancellation.Blocks.graded`](../../../StanleyConj/Gr36Cancellation.lean)
shows that the reduced complex keeps any grading by an additive group for
which the splittings are homogeneous. Over a polynomial ring over a field,
[`Gr36.Cancellation.Blocks.minimal`](../../../StanleyConj/Gr36Cancellation.lean)
proves that the reduced differential vanishes at the origin when the rank
of each original map at the origin is at most the number of selected
pivots. The identity $qdu=1$ gives the opposite inequality.

In [Gr36Resolution](../../../StanleyConj/S6Gr36Resolution.lean),
[`Gr36.Resolution.grusonSamWeyman2013_sec_6_3_minimal_resolution`](../../../StanleyConj/S6Gr36Resolution.lean)
is the proposition that R/I has an exact minimal resolution by free modules
with polynomial-linear differentials, graded by ordinary degree and the six
label weights, whose character in each homological degree counts the
semistandard tableaux of the shapes listed by Gruson, Sam and Weyman.
[`Gr36.Resolution.grusonSamWeyman2013_sec_6_3_of_certificate`](../../../StanleyConj/S6Gr36Resolution.lean)
proves that it follows from
[`Gr36.Resolution.HasCertificate`](../../../StanleyConj/S6Gr36Resolution.lean).
This is a sufficient condition. Constructing a certificate remained open.
A certificate requires the higher matrices with their leads, the relation
and coverage tests, a homogeneous polynomial pivot splitting with the
stated bounds on the ranks at the origin, and a count of the retained
basis by grade. Neither the general exactness theorem nor agreement of
numerical ranks proves these inputs.

`lake build StanleyConj.Gr36Resolution`, which also builds the
cancellation module, passed. The audit below reported only the three
standard axioms and no transitive admissions.

```sh
{ sed -e '1s/^import StanleyConj$/import StanleyConj.Gr36Resolution/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in Cancellation.Blocks.exact Cancellation.Blocks.onto Cancellation.Blocks.exact_zero Cancellation.Blocks.minimal Cancellation.Blocks.graded Cancellation.graded_of_columns Resolution.grusonSamWeyman2013_sec_6_3_of_certificate
do
  printf '#print axioms Gr36.%s\n#sorry_deps Gr36.%s\n' "$name" "$name"
done
} | lake env lean --stdin
```

## 4. Polynomial pivot inverses and the handoff

The results of this section are at the handoff commit
`97d93b780980871066659e39eab6bb644176479e`.

[Gr36Pivots](../../../StanleyConj/Gr36Pivots.lean) proves the lifting
argument. [`Gr36.Cancellation.exists_normalized`](../../../StanleyConj/Gr36Pivots.lean)
takes a homogeneous inclusion j of selected columns, the differential d,
and the homogeneous projection q to selected rows, where the selected rows
and columns have the same shifts. Suppose the square block $qdj$ is
bijective at the origin and only constants have weight zero. Then Lean
constructs homogeneous polynomial columns u with $qdu=1$ and the same image
as j. Since the images agree, the hypotheses on the coordinate splitting
can be checked on j.

Each product of entries in the determinant of the block has weight zero,
since the total shifts cancel. Hence
[`Gr36.Cancellation.det_constant`](../../../StanleyConj/Gr36Pivots.lean)
and [`Gr36.Cancellation.bijective_of_residue`](../../../StanleyConj/Gr36Pivots.lean)
deduce invertibility over the polynomial ring from invertibility over the
field. [`Gr36.Cancellation.component_map`](../../../StanleyConj/Gr36Pivots.lean)
proves that the maps commute with projection to a shifted homogeneous
component, which gives [`Gr36.Cancellation.graded_symm`](../../../StanleyConj/Gr36Pivots.lean)
for the inverse. For the grading by ordinary degree and labels, use
`Gr36.Cancellation.zero_weight_of_degree Gr36.Resolution.wt (fun _ => rfl)`
with both modules imported.

`lake build StanleyConj.Gr36Pivots StanleyConj.Gr36Resolution` passed. The
eight results below use only `propext`, `Classical.choice` and `Quot.sound`
and have no transitive admissions.

```sh
{ sed -e '1s/^import StanleyConj$/import StanleyConj.Gr36Pivots/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in Cancellation.det_constant Cancellation.graded_entry Cancellation.residue_matrix Cancellation.bijective_of_residue Cancellation.component_map Cancellation.graded_symm Cancellation.zero_weight_of_degree Cancellation.exists_normalized
do
  printf '#print axioms Gr36.%s\n#sorry_deps Gr36.%s\n' "$name" "$name"
done
} | lake env lean --stdin
```

### Status at the handoff

The explicit certificate was open on `codex/gr36-resolution`. The proposed
next step was to connect the separately developed ten-step construction to
the hypotheses on exactness and grading. For the cancellation, one has to
identify disjoint incoming and outgoing pivot coordinates and the retained
coordinates, verify equal shifts and invertibility of each block at the
origin, and give upper bounds on the ranks at the origin. Then apply
`Gr36.Cancellation.exists_normalized` to those blocks, and finally prove
the counts of the retained basis by grade against
[`Gr36.Resolution.multiplicity`](../../../StanleyConj/S6Gr36Resolution.lean).
The full resolution in characteristic zero and its torus characters in
each homological degree remained conditional.

**Later status.** On `codex/macdonald-flow-polytope`,
[`Gr36.cone_free_resolution`](../../../StanleyConj/S6Gr36ConeResolution.lean)
proves without hypotheses that R/I has a free resolution of length at most
ten graded by the six label counts, and
[`Gr36.Resolution.grusonSamWeyman2013_sec_6_3_of_selection`](../../../StanleyConj/S6Gr36Selection.lean)
reduces `Gr36.Resolution.grusonSamWeyman2013_sec_6_3_minimal_resolution` to the explicit data
[`Gr36.Resolution.Selection`](../../../StanleyConj/S6Gr36Selection.lean).
No `Gr36.Resolution.Selection` has been constructed in Lean. See
[construction_record.md, §9](construction_record.md#9-the-plücker-resolution-of-gr36)
and [plucker_resolution.md, §4](plucker_resolution.md#4-the-precise-remaining-lean-obligation).
