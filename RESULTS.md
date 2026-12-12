# Results catalog

This catalog gives the scope of selected results, their proof status, and where to find them in
Lean. The new 8.5 proofs link to this checkout. Older links use [the cataloged revision][revision]. See [Highlights]
for proof outlines and the [checked dependency report](scripts/highlights.expected) for the
axioms, named hypotheses, and transitive admissions of the highlighted declarations.

- [Stanley’s conjectures](#stanleys-conjectures)
- [Jack and Macdonald polynomials](#jack-and-macdonald-polynomials)
- [Canonical hook counts](#canonical-hook-counts)
- [Shifted Macdonald coefficients](#shifted-macdonald-coefficients)
- [The Petersen sum](#the-petersen-sum)
- [Union correspondence and geometric symmetry](#union-correspondence-and-geometric-symmetry)
- [Open statements](#open-statements)

## Stanley’s conjectures

### Conjecture 8.3 for the hook family

For all partitions `μ` and `λ` and all `k ≥ 0`, the integral Jack pairing with
`ν = (2, 1^k)` is a polynomial in `α` with nonnegative integer coefficients.

The proof uses **nine admitted results** from the literature, including two in the form needed
by this library. All nine occur in the geometric case of the proof.

[`UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds`][hook21]

R. P. Stanley states the conjecture for all triples in [*Some combinatorial properties of Jack symmetric functions*][stanley],
Conjecture 8.3, p. 110. [Proof outline and nine dependencies](HIGHLIGHTS.md#conjecture-83-for-ν--2-1k).

### Conjecture 8.5

At Schur Littlewood–Richardson multiplicity one, the integral Jack pairing is a product of
one hook per box, with equally many upper and lower hooks. [Stanley's statement][85-statement]
sets both counts equal to the size of the output partition. The proof relies on [eight published inputs](HIGHLIGHTS.md#stanleys-conjecture-85),
including the three in [Statement F_K](#the-k-theoretic-product-identity).

| Result | Declaration in [`UnionCorr.StanleySmooth`](StanleyConj/SmoothHornFinal.lean) |
| --- | --- |
| Smoothness at each multiplicity-one monomial point | [`statementS_holds`](StanleyConj/SmoothHornFinal.lean#L20) |
| Macdonald product | [`macdonald_c1_diagram_value_exists_holds`](StanleyConj/SmoothHornFinal.lean#L27) |
| [Stanley, Conjecture 8.5, (58)][stanley] and both hook counts | [`stanley1989_conj_8_5_c1_hook_product_holds`](StanleyConj/SmoothHornFinal.lean#L36) |
| One weight-zero diagram for Jack and Macdonald pairings | [`stanley_conj_8_5_macdonald_c1_common_diagram_exists_holds`](StanleyConj/SmoothHornFinal.lean#L42) |
| [Mickler, Conjecture 1.5][revisited] | [`mickler_2401_01582v3_conj_1_5_c1_diagram_exists_holds`](StanleyConj/SmoothHornFinal.lean#L51) |

The [proof of smoothness](notes/smoothness_horn_resolvent.md) supplies the hypothesis of the
[smooth-point implication][85-smoothness]. The [Macdonald specialization][85-macdonald]
then gives the Jack product.

## Jack and Macdonald polynomials

The orthogonality and triangularity conditions determine unique Jack and Macdonald families over
their respective rational-function fields. The library also proves the norm formulas and
the vertical and horizontal Macdonald Pieri rules. The declarations below have **no `sorry`
dependencies**.

| Result | Lean declaration |
| --- | --- |
| Jack existence and uniqueness over `ℚ(α)` | [`SymFun.macdonald1995_vi_sec_10_jack_exists_unique`][jack-unique] |
| Macdonald existence and uniqueness over `ℚ(q,t)` | [`SymFun.macdonald1995_vi_eq_4_7_exists_unique`][macdonald-unique] |
| Norms of the integral forms | [`SymFun.jackForm_jackJ_self`][jack-norm], [`MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds`][macdonald-norm] |
| Macdonald Pieri rules | [`macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds`][vertical-pieri], [`macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds`][horizontal-pieri] |

[I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald], 2nd ed.,
Chapter VI, §§4, 6 and 10. [Related results and proof outline](HIGHLIGHTS.md#jack-and-macdonald-polynomials).

## Canonical hook counts

At Schur multiplicity one, the [three partitions determine the number of upper
and lower hooks](notes/stanley_arm_leg_counts.md) for every arm and leg in a
common Jack and Macdonald diagram. After flipping the output states, any
permutation within a fixed arm and leg gives another common diagram.
The [tableau algorithm](notes/stanley_tableau_splits.md) and [Python code](scripts/stanley_tableau_hooks.py)
compute the counts from one filling. The [rigid honeycomb formula](notes/stanley_honeycomb_formula.md)
and [its implementation](scripts/stanley_honeycomb_pair.py) give the
diagram without interpolation. For each leg the [arm intervals](notes/stanley_honeycomb_hooks.md)
have endpoints linear in the root densities.

The [illustrated guide](notes/stanley_honeycomb_examples.md) works out five diagrams
from one-box leaves. The [offline explorer](notes/stanley_honeycomb_explorer.html)
shows the equations and the rank change for each box. The
[proof companion](notes/stanley_honeycomb_proof.md) explains why the signed
transpose and the horizontal sum compute the tangent relations.

[`UnionCorr.StanleySmooth.Honeycomb.honeycomb_formula`](StanleyConj/HoneycombProduct.lean)
proves that the binary rule gives a weight-zero diagram for both
norm-cleared pairings whenever the Schur coefficient is one.
[`UnionCorr.StanleySmooth.Honeycomb.Cuts.common_iff`](StanleyConj/HoneycombCuts.lean)
characterizes all such diagrams by rational row codimensions from any
tree of boundary cuts. The calculation needs no child LR coefficients.
The [proof outline](notes/stanley_honeycomb_formula.md#lean-proof-status)
includes the two-center lift and independence of the cuts and padding.

[`UnionCorr.StanleySmooth.armLegCount_eq_of_macPair_eq_value`](StanleyConj/SmoothArmLeg.lean#L220)
proves necessity from the Macdonald identity without admissions.
[`UnionCorr.StanleySmooth.canonical_arm_leg_counts`](StanleyConj/SmoothArmLeg.lean#L268)
proves existence and the converse using the [eight published inputs](HIGHLIGHTS.md#stanleys-conjecture-85)
of the multiplicity-one proof.

## Shifted Macdonald coefficients

The normalized shifted Macdonald multiplication coefficients belong to `ℚ[q±¹, t±¹]`.
For a one-box pivot in any one of the three partitions, the coefficients agree modulo the
shared hook after the power-of-`t` normalization in Theorem 2. Theorem 3 proves that the
shift map preserves the Laurent coefficient lattice in both directions. These results have
**no `sorry` dependencies**.

[Laurentness][shifted-laurent], [pivots in `μ`][pivot-mu], [in `ν`][pivot-nu],
[and in `λ`][pivot-lambda], and [the Laurent shift isomorphism][shift-iff].

[R. Mickler, *Congruences of shifted Jack Littlewood–Richardson coefficients*][congruences],
v3, Theorems 2 and 3. [Normalization and congruence formulas](HIGHLIGHTS.md#macdonald-laurent-and-pivot-congruences).

## The Petersen sum

At the base triple `((2, 1), (2, 1); (3, 2, 1))`, Mickler’s 26 Petersen diagrams give the integral
Jack pairing. Lean also verifies the Macdonald sum on the same diagrams, with Laurent
coefficients and the diagram-weight factor in the substitution `t = s²q`.

Both base-triple identities are **proved without `sorry`**. The general seven-parameter
window identity is stated in Lean and remains open.

[`MacStanleySums.C2.jackPair_eq_petersenJackValue`][petersen-jack] and
[`MacStanleySums.C2.phiPetersen_represents`][petersen-macdonald].

[R. Mickler, *The Stanley conjecture revisited*][revisited], v3, Equation (48),
and [*Hidden Structure of Jack Littlewood–Richardson Coefficients*][hidden], v1, Observation 1.9,
Equation (15). [Formula, diagram conventions, and the window family](HIGHLIGHTS.md#micklers-26-term-petersen-sum).

## Union correspondence and geometric symmetry

### Tangent-cone formulas

For every size-matched triple of partitions, the integral Jack pairing agrees with a signed,
specialized multidegree of the tangent cone to the union correspondence at the corresponding
fixed point. [`UnionCorr.unionJack`][union-jack] uses **two admitted results** from the literature
in the form needed here. [Tangent-cone formulas and sources](HIGHLIGHTS.md#the-geometry-the-union-correspondence).

### The K-theoretic product identity

[Statement F_K][fk-theorem] says that the normalized fixed-point map takes convolution
along the union correspondence to multiplication of symmetric functions. It holds for
every Macdonald family and all finitely supported classes. At matching sizes,
[`UnionCorr.coefK_eq_shiftedLR`][fk-coefficient] identifies the geometric coefficient
with the coefficient in the shifted integral Macdonald product.

The proof uses **three cited results**. Ordered-cover flatness and smoothness near a
regular point of the ambient chart enter the [Tor comparison][fk-comparison].
Haiman’s monomial fibre character gives the symmetric-function evaluation.
[Proof map](notes/haiman_isospectral_product.md#proof-map-for-statement-f_k)
and [precise citations](HIGHLIGHTS.md#statement-f_k).

Lean proves [the equivalence][fk-iff] of F_K with Claim K and off-union vanishing
without `sorry`. [`UnionCorr.unionMacAll`][fk-all] gives the tangent-cone formula
at all matching triples and [`UnionCorr.unionMac`][union-mac] restricts it to the
correspondence. [`UnionCorr.offUnionVanish`][union-vanish] also follows directly
by vanishing of the derived fibre, independently of the jet calculation.

### Geometric Weyl symmetries

A group action by monomial symmetries of the ideal, compatible with its coordinate weights,
preserves the specialized multidegree under the induced action on character specializations.
The library also constructs a lattice-group action preserving the frame in the larger hook
family and proves that the geometric Weyl group of the explicit CASE2 quadratic model has order
23,040.

These results are **proved without `sorry`**. Identifying the CASE2 model with the reduced
tangent cone modulo its vertex space remains open.

[`UnionCorr.MonSymm.specialize_mdeg_invariant`][weyl-mdeg],
[`UnionCorr.WeylInv.latticeGroupY_le_frameSymm`][weyl-frame], and
[`UnionCorr.Case2.case2GeometricWeyl_card`][weyl-case2].

[Group definitions, the three models, and what remains open](HIGHLIGHTS.md#geometric-symmetries).

## Open statements

The following conjectures have proposition definitions in this revision. The catalog links to
those statements and to the partial results above where available.

| Statement | Lean and related results |
| --- | --- |
| [Stanley][stanley], Conjecture 8.3 for general triples | [General statement][83-all] and [proof for the hook family](#conjecture-83-for-the-hook-family) |
| [Ben Dali and D’Adderio][bdd], §5.2.2, Conjecture 3 | [Nonnegativity of the normalized Macdonald pairings in the prescribed parameters][bdd-open] |
| [Mickler][revisited], Conjecture 1.7, Jack case | [General structure statement][structure-open] and [conditional Jack diagram expansions](HIGHLIGHTS.md#jack-stanley-sums) |
| [Mickler][hidden], Conjecture 1.7, Equation (11) | [Seven-parameter Petersen window statement][petersen-window] and [verified base triple](#the-petersen-sum) |

[Highlights]: HIGHLIGHTS.md
[revision]: https://github.com/ryanmickler/StanleyConjecture/tree/7c26c592cb0cdaf394a5ed26916effe068e9b118
[stanley]: https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf
[macdonald]: https://academic.oup.com/book/52932
[congruences]: https://arxiv.org/abs/2606.17822v3
[revisited]: https://arxiv.org/abs/2401.01582v3
[hidden]: https://arxiv.org/abs/2605.10608v1
[bdd]: https://arxiv.org/abs/2404.03904v2
[hook21]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/Hook21Target.lean#L41
[85-macdonald]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/MacStanleyC1.lean#L257
[85-smoothness]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/StanleySmoothFinal.lean#L85
[jack-unique]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/JackLimitMain.lean#L78
[macdonald-unique]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/MacdonaldExists.lean#L36
[jack-norm]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/JackLimitMain.lean#L42
[macdonald-norm]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/MacNormFormula.lean#L377
[vertical-pieri]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/MacVPieri.lean#L409
[horizontal-pieri]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/MacPieriHolds.lean#L46
[shifted-laurent]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/MacCongruenceMain.lean#L102
[pivot-mu]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/MacCongruenceMain.lean#L202
[pivot-nu]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/MacCongruenceMain.lean#L189
[pivot-lambda]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/MacCongruenceMain.lean#L177
[shift-iff]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/MacShiftLaurentMain.lean#L204
[petersen-jack]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/S6DirectStanleySum.lean#L763
[petersen-macdonald]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/S6DirectStanleySum.lean#L1279
[union-jack]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/TangentSpaceProof.lean#L546
[fk-iff]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/TangentSpaceProof.lean#L562
[fk-comparison]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/UnionFKJetComparison.lean#L120
[fk-theorem]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/UnionFKTheorem.lean#L83
[fk-coefficient]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/UnionFKTheorem.lean#L96
[fk-all]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/UnionFKTheorem.lean#L112
[union-mac]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/UnionFKTheorem.lean#L124
[union-vanish]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/UnionFKOffUnion.lean#L116
[weyl-mdeg]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/GenGeometricWeyl.lean#L575
[weyl-frame]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/ZetaStanleyChambers.lean#L50
[weyl-case2]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/Case2GeometricWeyl.lean#L50
[83-all]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/Conjectures.lean#L75
[85-statement]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/Conjectures.lean#L84
[bdd-open]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/Conjectures.lean#L126
[structure-open]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/Conjectures.lean#L136
[petersen-window]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/S6MicklerWindows.lean#L138
