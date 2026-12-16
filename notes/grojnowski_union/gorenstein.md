# The union correspondence is Gorenstein

## Statement

Let μ and ν be nonempty diagrams and let λ have size
$N:=\lvert\mu\rvert+\lvert\nu\rvert$. In the product of the three
Hilbert charts of μ, ν and λ, the
quotient of the polynomial ring in the border coordinates by
`unionIdeal μ ν lam` is Gorenstein. The ideal consists of the functions
vanishing on the graph of disjoint union. The theorem applies to every
prime of the quotient, regardless of the Littlewood–Richardson
coefficient of the triple at its monomial point. Its statement uses
`Dualizing.IsGorensteinRing` from
Axiom Math Stacks. At each prime, the local ring viewed as a complex
in degree zero is a dualizing complex.

The Lean theorem `UnionCorr.Isospectral.union_isGorensteinRing` is in
[`StanleyConj.UnionGorensteinRing`](../../StanleyConj/UnionGorensteinRing.lean),
imported by the umbrella. The proof uses the ordered resolution of the
union itself. It makes no claim about the tangent cone or the equivariant
weight of a generator of the dualizing module. The case of an empty input,
where the union map is the identity on the other input, is outside this
Lean statement.

## Local criterion

Take nonempty input diagrams μ and ν, an output diagram λ and a bijection
from the cells of λ to the disjoint sum of the two input cell sets. Write
N for the size of λ. Let q be any prime of the triple chart containing the
image of the union ideal. Write R for the ambient chart localized at q,
J for the extended union ideal and k for the residue field of R.

Import `StanleyConj.UnionGorenstein`. The Lean theorem
`UnionCorr.Isospectral.unionAtPrime_gorenstein` proves that R is regular
local and that R/J is Cohen–Macaulay of codimension 2N. The quotient
has a finite projective resolution of length at most 2N with last Betti
number one. The last equality is
`UnionCorr.Isospectral.unionAtPrime_finrank_topTor`.

$$ \dim_k \mathrm{Tor}^{R}_{2N}(R/J,k)=1 $$

These are the conditions in
`UnionCorr.Isospectral.GorensteinQuotientInCodimension`. We use the
perfect quotient criterion from §1 of `one_axis.md`. The last step
below deduces the Stacks definition from this criterion.

The proof uses three notes in `ryanmickler/StanleyConjecture`. The
two working copies were uncommitted when checked, so the identifiers
below distinguish the base commits from the exact file contents.

- `notes/inprogress/prove-tangent-cone-cm/one_axis.md`, §1, 15 December
  2026, `devin/prove-tangent-cone-cm` at `9c04f38`, Git blob
  `09bde9eea0f5707ec7559501de34163d8bc6f1d5`.
- `notes/inprogress/macdonald_flow_polytope/union_canonical.md`, §3,
  16 December 2026, `codex/macdonald-flow-polytope` at `72beb16`, Git blob
  `88b5e281d6f8a1f8fa3d68373e3b796447973472`.
- `notes/bdd_artin.md`, §2, Proposition 2, commit `52e4bc7` on
  `codex/stanley-83`.

## Proof

All declarations below are in `UnionCorr.Isospectral`.

- `UnionGorensteinLocal` chooses a free open containing q and identifies
  zeroth homology with the actual quotient by base change. Positive
  exactness gives `unionAtPrime_resolution`, which proves the existence
  of a resolution with exactly this underlying complex. The cycle height bound applies
  to all primes in the support. In `UnionGorensteinCM`,
  `quotient_cm_of_resolution` combines the resulting dimension bound with
  a regular sequence from local acyclicity. Depth is computed over R/J.
- `UnionGorensteinPairing`, `UnionGorensteinTop` and `UnionGorensteinFibre`
  implement the endpoint calculation in `notes/bdd_artin.md`, §2,
  Proposition 2, and `union_canonical.md`, §3. Evaluation on a coordinate basis
  identifies top forms with their coefficients. The determinant sign
  is trivial because each label occurs twice. Contraction and averaging
  identify the top cycles with invariant functionals killing the
  coordinate differences. Testing on rank-one maps and using the
  multiplication pairings identifies those functionals with equivariant
  polynomial maps from the output to the input product. The dual of this
  Hom is zeroth homology.
- [`UnionGorensteinAlternant`](../../StanleyConj/UnionGorensteinAlternant.lean)
  uses `orderedAlternatingCoefficient_vanishes_on_family` to descend the
  determinant to the ordered algebra. Multiplication followed by this
  functional defines `orderedAlternantPairing`. Relabelling permutes
  the determinant rows. The functional commutes with specialization.
  In `perfect_on_field_of_projective`, a splitting through a finite free
  module expresses every fibre functional as a linear combination of
  specializations of functionals on the chart.
- [`UnionGorensteinHaiman`](../../StanleyConj/UnionGorensteinHaiman.lean)
  applies `orderedSpectrumFibre_finite` (proved in Lean) and
  `orderedSpectrumFibre_flat` (from the existing Haiman flatness input)
  over the Noetherian reduced chart. The ordered algebra is therefore
  finite projective. The perfect chart pairing specializes to a perfect
  pairing at any field-valued point. `orderedFibre_pairing`
  proves self-adjointness for multiplication and the sign formula for
  any labelling. `hasOrderedFibrePairings_of_haiman` takes the tensor
  product of the input pairings and transports it through the ordered
  quotient equivalence. The two signs multiply to the restriction of
  the output sign.
- `UnionGorenstein` computes derived scalar extension along the residue
  map with this projective resolution. Since q contains the image of
  the union ideal, the zeroth fibre is k. Equality of dimensions gives
  the top Tor formula.

### From type one to the dualizing complex

The next two modules are in `UnionCorr.TypeOne`. They work for any
Cohen–Macaulay quotient of a regular local ring with positive
codimension c and a finite projective resolution of length at most c.
The Lean statements use additivity of extension of scalars to the residue
field. The instance `UnionCorr.Isospectral.extendScalars_additive` in
`UnionKernelDerivedFibre` supplies it in the application.

1. [`UnionTypeOneBetti`](../../StanleyConj/UnionTypeOneBetti.lean)
   proves `cyclic_of_last_betti_one`. Tensoring the resolution with k
   identifies the last Tor with the kernel of the reduced last
   differential. Its dimension is the last Betti number. Choose
   a linear functional generating the dual of this one-dimensional
   kernel and lift it to the dual of the last free module. Modulo
   the transpose of the last differential, this lift generates
   after reduction. Nakayama's lemma makes the last Ext module
   cyclic. This works for a nonminimal resolution.
2. [`UnionTypeOne`](../../StanleyConj/UnionTypeOne.lean) proves
   `gorenstein_of_last_betti_one`. Local duality concentrates the
   dualizing complex of the quotient in degree c. Its cohomology is
   the last Ext module. Any scalar killing a generator kills this
   entire module, hence its identity morphism in the derived category
   and every derived endomorphism in degree zero. The endomorphism
   module is free of rank one over the quotient, so the scalar is
   zero. The cyclic module is therefore isomorphic to the quotient.
   Shifting the dualizing complex to degree zero gives the Stacks
   definition.

The input on duality is the Lean proof in [Axiom Math Stacks](https://github.com/AxiomMath/Stacks/tree/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/RingTheory/Dualizing).
In particular `Dualizing.eq_of_nontrivial_ext_of_isCohenMacaulayAtMaximalIdeal`
locates the nonzero cohomology and `Dualizing.nonempty_endLinearEquiv_derivedHom`
identifies the endomorphism module.

In `UnionGorensteinRing`, `unionChartQuotientEquiv` identifies the
border-coordinate quotient with the quotient in the tensor product
of the three chart rings. The coordinate map is surjective and the
union ideal contains its kernel. The theorem `isGorensteinRing_of_local_criterion`
localizes this equivalence at each prime, identifies the local ring
with a quotient of the ambient local ring and applies the criterion.
The final result only requires the two positive sizes and their sum.

## Admissions and checks

The local criterion for the union and the final theorem each have
exactly two transitive admissions. Both are
published inputs from Haiman,
[*Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*, arXiv:math/0010246v2](https://arxiv.org/pdf/math/0010246v2#page=19).

- `haiman2001_theorem_1_orderedChart_flat` is the existing flatness
  input from Theorem 1, p. 19, and §5.1, p. 57.
- `haiman2001_prop_3_7_4_orderedChart_pairing` is the sole new
  admission. It asserts bijectivity of the concrete pairing on one
  reduced chart, using the monomial basis to trivialize the determinant
  line. See Haiman, Proposition 3.7.2, (38)–(39), p. 17, Proposition
  3.7.3, pp. 17–18, proof of Proposition 3.7.4, (44)–(45), and Theorem 1,
  p. 19. We checked these passages in the v2 PDF on 16 December 2026.

Haiman proves the sheaf isomorphism globally. Theorem 1 and Proposition
3.7.3 give the n! conjecture for every partition of n. In the first
paragraph of the proof of Proposition 3.7.4, the torus-invariant open
set U where (39) has rank n! contains every monomial ideal. Each torus
orbit closure contains a monomial ideal, so $U=H_n$. In the paragraph
after (45), the constant full rank gives an isomorphism of sheaves
on the whole Hilbert scheme. Lean uses its restriction to one chart
and proves the passage to field fibres. The fibre ideal is specialized
from the reduced total cover. Taking a radical after specialization
could change it.

`#print axioms` and `#sorry_deps` from `tools/SorryDeps.lean` ran via
`lake env lean --stdin` with the new modules imported. The generic
`orderedAlternantPairing`, `orderedAlternant_relabel`,
`perfect_on_field_of_projective`, `quotient_cm_of_resolution`,
`nonempty_orderedTopCyclesEquivHom` and
`finrank_orderedTopHomology_eq_zeroDegree` use only `propext`,
`Classical.choice` and `Quot.sound`. The last two take the pairing
hypothesis. The local resolution, `unionAtPrime_cm`,
`unionAtPrime_derivedFibreIso` and
`unionAtPrime_finrank_topTor_of_pairings` additionally use `sorryAx`
only through flatness. The extra dependency in the final theorems
comes from `hasOrderedFibrePairings_of_haiman`.

- `lake build` passed with `StanleyConj.UnionGorensteinRing` imported
  by the umbrella. The result uses the two Haiman inputs above.
  `#print axioms` and `#sorry_deps` confirm that both the general
  criterion and `isGorensteinRing_of_local_criterion` use only
  `propext`, `Classical.choice` and `Quot.sound`.
- `python3 scripts/sorry_report.py --strict` on the integrated build
  log classified the 18 direct admissions across the library as 15
  cited and three published with a contribution from our notes.
- `bash tools/check_layers.sh` found zero offending imports.
- Targeted kernel replay with `lean -j1 scripts/Replay.lean` passed
  for the eleven new modules and the umbrella, setting `REPLAY_MODULE`
  and the library path as in `scripts/replay.py`.
- `lake env lean scripts/Highlights.lean` added only the general
  criterion and the theorem on the union to the dependency report.
