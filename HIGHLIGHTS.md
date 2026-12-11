# Highlights

This page records which results are proved, what they depend on, and which are only stated.
[`scripts/Highlights.lean`](scripts/Highlights.lean) reports the axioms, transitive `sorry`
dependencies, and selected explicit hypotheses for the main declarations. CI compares that
output with [`scripts/highlights.expected`](scripts/highlights.expected); the explanations here
are maintained separately. [`scripts/sorry_report.py`](scripts/sorry_report.py) lists declarations
that themselves contain `sorry`.

**Reading the status**

* **Proved**: the declaration has no `sorry` dependencies and uses only standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
* **Proved, up to cited results**: the proof depends on cited results left as `sorry`, including
  results whose form in this library is ours.
* **Conditional**: the theorem takes a named proposition as an explicit hypothesis. Any additional
  `sorry` dependencies are listed separately.
* **Stated**: a proposition with no proof in this library. Defining it does not add an axiom.

## Stanley's conjectures

### Conjecture 8.3 for `ν = (2, 1^k)`

**Proved, up to nine cited results.** For every `μ`, `λ` and `k`, the integral pairing
`⟨J_μ J_{(2,1^k)}, J_λ⟩_α` is a polynomial in `α` with coefficients in `ℕ`
(`stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds`).
[`Hook21Target.lean`](StanleyConj/Hook21Target.lean) assembles the cases:

1. The double Pieri rule writes the coefficient as `g_T = c_μ c_ν c'_λ g^P_T`, with
   `g^P_T = Σ_ρ ψ'_{ρ/μ} ψ'_{λ/ρ} − c_k [λ/μ vertical] ψ'_{λ/μ}` (`Hook21.jackPair_hook21`).
2. Then the shape of `λ/μ` gives the cases.
   * A vertical strip in at least three columns: the proof uses the geometry of the union
     correspondence (`stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_holds`).
   * A two-column vertical strip or a horizontal domino with a vertical `k`-strip: **proved without
     `sorry`**, by cancelling the denominators of an explicit formula against hook factors in
     the first case (`Hook21.natPoly_twoCol`) and by a Stanley diagram with switches in the
     second (`Hook21.natPoly_domino`).
   * A one-column vertical strip or any other shape: `g^P_T = 0`, also without `sorry`.

All nine `sorry` dependencies are in the geometric case. None assumes a case of Conjecture 8.3:

* Knutson–Miller 2005, Theorem D and Theorem I.7.1 (multidegrees);
* Gangopadhyay–Rasul–Sebastian, arXiv:2209.09003v2, Theorem 3.8 (irreducibility of nested Hilbert
  schemes);
* four lemmas of the Stacks Project (tags 00MG, 00TF, 00TS, 033B);
* the product of the strata classes (Statement F: credited to Grojnowski, Math. Res. Lett. 3 (1996),
  and stated without proof by Costello–Grojnowski, arXiv:math/0310189v1, Theorems 6.1.1 and 6.1.2; the
  form in the classes of the strata closures, and its proof, are ours) and Nakajima's Jack fixed-point
  theorem (arXiv:1401.6782v1, Theorem 3.18, through our dictionary).

### Conjecture 8.5

The hook-product statement is equivalent to the weight-zero Stanley-diagram formulation
(Mickler's Conjecture 1.5); see [`Conjectures.lean`](StanleyConj/Conjectures.lean).

* **Macdonald-to-Jack implication.** [`MacStanleyC1.lean`](StanleyConj/MacStanleyC1.lean) proves,
  without `sorry`, that the Macdonald hook-product conjecture at `c^λ_{μν} = 1`
  (`macdonald_c1_diagram_value_exists`) implies 8.5. The Macdonald equality forces the diagram
  to have weight zero, and the Jack limit gives the Jack equality for that diagram.
* **Geometric route.** Statement (S) asks for smoothness of the union correspondence at every
  torus-fixed point `I_T` with `c^λ_{μν} = 1`. Smoothness and Claim K give the Macdonald hook
  product; the Jack limit then gives 8.5. The theorem in
  [`StanleySmoothFinal.lean`](StanleyConj/StanleySmoothFinal.lean) assumes (S) and reaches one
  `sorry`, through Claim K: the K-theoretic product identity `F_K`.
* **Progress on (S).** At a size-matched point on the correspondence, smoothness is equivalent
  to isotropy of the Zariski tangent space or, equivalently, vanishing of the quadratic trace
  equation in the conormal fibre. A tangent-space dimension of at most `2|λ|` also suffices.
  These criteria use neither Claim K nor `sorry`
  ([tangent-space criterion](StanleyConj/SmoothTangentCriterion.lean),
  [trace criterion](StanleyConj/SmoothMoment.lean)). The empty-input case is `sorry`-free.
  The [one-box second input](StanleyConj/SmoothWindowOneBox.lean) uses five cited window-germ
  results left as `sorry`; the [column second input](StanleyConj/SmoothWindowColumn.lean) also
  uses `F_K` to put the fixed point on the correspondence.

### Jack Stanley sums

For Mickler's [Conjecture 1.7](https://arxiv.org/abs/2401.01582v3),
[`StanleySumCor.lean`](StanleyConj/StanleySumCor.lean) gives a Stanley-diagram expansion with
integer coefficients for every size-matched triple. For triples containing boxes with arm and
leg lengths `(1, 0)`, `(0, 1)` and `(0, 0)`, the coefficients also satisfy `Σ_D c_D wt(D) = 0`.
Both conclusions assume `StanleyDegeneration` and `JackAtOne` and use two cited results left as
`sorry`: the product of the strata classes and Nakajima's fixed-point theorem.

## Macdonald Laurent and pivot congruences

The Macdonald results of Mickler's [congruences paper](https://arxiv.org/abs/2606.17822v3) are
proved without `sorry`:

* **Theorem 2:** The normalized shifted Macdonald coefficients `g^λ_{μν}(q,t)` lie in
  `ℚ[q^±, t^±]`. After the twist by `t^{-n(μ,ν,λ)}`, they satisfy congruences modulo the shared
  hook for pivots in any of `λ`, `μ` or `ν`
  ([`MacCongruenceMain.lean`](StanleyConj/MacCongruenceMain.lean)).
* **Theorem 3:** The shift map preserves the Laurent coefficient lattice in both directions
  ([`MacShiftLaurentMain.lean`](StanleyConj/MacShiftLaurentMain.lean)).

The supporting results are the output and input congruences (Propositions 5 and 7), the skew
Laurent property (Proposition 6), and the dual-Laurent skew-sum lemma (Lemma 8); see
[`MacCongruenceMain.lean`](StanleyConj/MacCongruenceMain.lean) and
[`MacSkewDualityMain.lean`](StanleyConj/MacSkewDualityMain.lean).

## Jack and Macdonald polynomials

All proved, with no `sorry`:

* existence and uniqueness of the Jack family (`macdonald1995_vi_sec_10_jack_exists_unique`) and of
  the Macdonald family (`macdonald1995_vi_eq_4_7_exists_unique`);
* for Macdonald polynomials: the eigen-equation (VI (4.15)), the vertical and horizontal Pieri rules
  (VI (6.24)(iv) and (i)) and the norm formula (VI (6.19));
* for Jack polynomials: the vertical Pieri rule of Knop–Sahi (Theorem 6.3), the norm formula
  (`jackForm_jackJ_self`), and Stanley's Theorem 6.1 (one-row Pieri rule) and Corollary 3.5
  (duality).

The Jack results are obtained as residues at the Jack limit of the Macdonald ones
(`JackLimit*.lean`), and also directly over `ℚ(α)` for Stanley's two.

## Matveev–Wei, and the weight of a Stanley diagram

* The Matveev–Wei rule for triples with Kostka number 1 (`mw_rule_holds`) and their Theorem 1.4 as
  printed (`matveev_wei_2301_06500v1_thm_1_4_as_printed`) are proved.
* If the Macdonald coefficient of a triple is the value of a Stanley diagram `D`, then `D` has weight
  `0` (`weight_eq_zero_of_macPair_eq_value`). Proved.
* The Jack analogue is false by an exact [Sage computation](checks/jack_weight_counterexample.sage),
  not a Lean proof. At `T = ((2), (2); (2, 2))`, the coefficient of `J_(2,2)` in `J_(2)²` is
  `2α²/((2α+1)(α+1))`. Multiplying by the squared norm of `J_(2,2)` gives the integral pairing
  `8α⁴(α+1)(α+2)`. A weight-`−1` diagram gives the former as a hook quotient and the latter as
  a hook product. The same triple also has weight-zero diagrams, so this does not contradict 8.5.

## The geometry: the union correspondence

The route to nonnegativity is that `g_T` is proportional to the multidegree of a variety, and that the
variety is of a type whose multidegrees are nonnegative combinations of products of weights.
`UnionCorr.unionJack` is the proportionality `[TC_T] = (−1)^N g_T [V_T]` at `ε₁ = α`, `ε₂ = −1`, where
`TC_T` is the tangent cone at the fixed point `I_T` of the union correspondence, a subvariety of a
product of three Hilbert schemes of points of the plane.

| Result | Lean name | Status |
|---|---|---|
| The proportionality of `g_T` to the multidegree | `UnionCorr.unionJack` | Proved, up to 2 cited results (the product of the strata classes, Nakajima's theorem) |
| At a smooth, size-matched point of the correspondence, the tangent cone is Lagrangian of dimension `2 * λ.size` | `UnionCorr.StanleySmooth.tangentCone_lagrangian` | Proved |
| At a size-matched point on the correspondence, the local dimension is at least `2 * λ.size` | `UnionCorr.StanleySmooth.unionDimLowerBound` | Proved |

**Three-column symmetry.** The geometric class `classP 3` is invariant under the `S₆ × ℤ₂`
substitutions on its six weight generators. For `ν = (2, 1^k)` and vertical strips in three
columns, the factor `P_C` of the Jack formula agrees for triples whose weights are related by
those substitutions. Both are proved without `sorry`; neither asserts invariance of the full
Jack coefficient ([`S6WeylInvariance.lean`](StanleyConj/S6WeylInvariance.lean)).

**Claim K.** [`TangentSpaceProof.lean`](StanleyConj/TangentSpaceProof.lean) proves without `sorry`
that the K-theoretic product identity `F_K` is equivalent to Claim K (the Macdonald tangent-cone
formula) **together with** vanishing off the correspondence. The two consequences
`UnionCorr.unionMac` and `UnionCorr.offUnionVanish` both depend on `F_K`, which is left as `sorry`
in [`UnionFKTheorem.lean`](StanleyConj/UnionFKTheorem.lean). The
[power-sum normalization](StanleyConj/UnionFKHaiman.lean) (Lemma C.1) and
[recovery of factor ideals](StanleyConj/UnionFKProductIdeals.lean) (Theorem F.1, Step 5)
are formalized; the geometric identification needed for `F_K` is not.

## What remains open or unformalized

* Stanley's Conjecture 8.3 for all triples and Conjecture 8.5 (equivalently, Mickler's
  Conjecture 1.5) remain open, as do the Macdonald hook-product conjecture at `c = 1`,
  Mickler's general structure conjecture (Conjecture 1.7), and
  [Ben Dali–D'Adderio's Conjecture 3](https://arxiv.org/abs/2404.03904v2).
* Statements (S) and (W), `StanleyDegeneration`, and `JackAtOne` remain unproved in Lean. They
  appear as explicit hypotheses, not as axioms.
* Mickler's maximal-filling theorem (Theorem 1.11, Stanley's Proposition 8.6) is stated but not
  fully formalized. The hook cancellation and the diagram weight are proved
  (`MaxFill.maxFill_cancellation`, `weight_maxFillDiagram`); the assembly with the Pieri rules
  and Jack limit remains.

## What is left as `sorry`

The inventory has 13 declarations: 10 cited results of other authors, 2 published results in the
form needed here (the product of the strata classes and Nakajima's fixed-point theorem), and
1 unpublished result of ours (`F_K`). CI publishes the generated `sorry-report/SORRIES.md` and
`sorry-report/sorries.json`, with the statements and sources, as the `sorry-report` artifact.
