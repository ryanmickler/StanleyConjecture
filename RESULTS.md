# Results catalog

This catalog gives the scope of selected results, their proof status, and where to find them in
Lean. Declaration links point to this checkout or to [a pinned revision][revision].
[Highlights] gives proof outlines. The [checked dependency report](scripts/highlights.expected)
lists the axioms, named hypotheses, and transitive admissions of the highlighted declarations.

- [Stanley’s conjectures](#stanleys-conjectures)
- [Canonical hook counts](#canonical-hook-counts)
- [Jack and Macdonald polynomials](#jack-and-macdonald-polynomials)
- [Rectangular Jack pairings and unions](#rectangular-jack-pairings-and-unions)
- [Shifted Jack coefficients](#shifted-jack-coefficients)
- [Shifted Macdonald coefficients](#shifted-macdonald-coefficients)
- [The Petersen sum](#the-petersen-sum)
- [Union correspondence and geometric symmetry](#union-correspondence-and-geometric-symmetry)
- [Open statements](#open-statements)

## Stanley’s conjectures

### Conjecture 8.3 for the hook family

For all partitions `μ` and `λ` and all `k ≥ 0`, the integral Jack pairing with
`ν = (2, 1^k)` is a polynomial in `α` with nonnegative integer coefficients.

With both inputs `(2,1)`, the added boxes marked + illustrate the [five proof cases](HIGHLIGHTS.md#five-skew-shapes).
Here `c` is the Schur coefficient.

[<img src="docs/hook-cases.svg" alt="The five skew shapes have Schur coefficients 0, 1, 2, 1 and 0" width="520">](HIGHLIGHTS.md#five-skew-shapes)

[`UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_of_bdd_and_pieri`](StanleyConj/Hook21Combined.lean)
has **no admissions**. At multiplicity greater than one it specializes the normalized
Macdonald expansion. At multiplicity zero or one it uses Jack double Pieri.

The independent geometric proof uses **eight admissions**. Five are external results. Three include
arguments from our notes about nested pairs in charts, the product of stratum classes
and the Jack fixed-point formula. The other cases use no admissions.

[`UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds`][hook21]

R. P. Stanley states the conjecture for all triples in [*Some combinatorial properties of Jack symmetric functions*][stanley],
Conjecture 8.3, p. 110. [Both proofs and their dependencies](HIGHLIGHTS.md#conjecture-83-for-ν--2-1k).

### Macdonald nonnegativity for the hook family

[Ben Dali and D’Adderio][bdd], Conjecture 3, holds for every pair of
partitions `μ`, `λ` and every `k ≥ 0` with input `ν = (2, 1^k)`. The normalized
pairing belongs to `ℕ[α,γ]`. Either input may be the hook.
Its constant term in `γ` is the integral Jack pairing. The [comparison
guide](notes/bdd_hook_comparison.md) explains the normalization, works
out the higher coefficients in an example and compares both proofs by
Schur multiplicity.

[`UnionCorr.Zeta.bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_nu_eq_2_1k_holds`](StanleyConj/Hook21BddTarget.lean#L77)

The [proof at Schur multiplicity above one](notes/bdd_hook_fan.md#lean-proof-map)
has no admissions. The other cases use the [five cited inputs of the
multiplicity-one theorem](HIGHLIGHTS.md#stanleys-conjecture-85).

### Conjecture 8.5

When the Schur coefficient is one, the integral Jack pairing is a product of one
hook per box of the three diagrams. [Stanley's statement][85-statement] requires
as many upper hooks as boxes in the output partition and the same number of lower
hooks. All five proofs use [five published inputs](HIGHLIGHTS.md#stanleys-conjecture-85),
including the two in [Statement F_K](#the-k-theoretic-product-identity).

[<img src="docs/six-hooks.svg" alt="The same six hooks give the Macdonald and Jack pairings for (1), (2) and (2,1)" width="450">](HIGHLIGHTS.md#six-hooks-and-the-jack-limit)

[How to read the six hooks and take the Jack limit](HIGHLIGHTS.md#six-hooks-and-the-jack-limit).

Import [`StanleyConj.SmoothHornFinal`](StanleyConj/SmoothHornFinal.lean) and open
`UnionCorr.StanleySmooth`. The [guide to the proof](notes/smoothness_horn_resolvent.md#reading-the-lean-proof)
includes an example that specifies the dimension of the tangent cone.

| Result | Declaration |
| --- | --- |
| Statement (S) at every multiplicity-one monomial point | [`statementS_holds`](StanleyConj/SmoothHornFinal.lean#L29) |
| Macdonald product | [`macdonald_c1_diagram_value_exists_holds`](StanleyConj/SmoothHornFinal.lean#L36) |
| [Stanley, Conjecture 8.5, (58)][stanley] and both hook counts | [`stanley1989_conj_8_5_c1_hook_product_holds`](StanleyConj/SmoothHornFinal.lean#L45) |
| One weight-zero diagram for Jack and Macdonald pairings | [`stanley_conj_8_5_macdonald_c1_common_diagram_exists_holds`](StanleyConj/SmoothHornFinal.lean#L51) |
| [Mickler, Conjecture 1.5][revisited] | [`mickler_2401_01582v3_conj_1_5_c1_diagram_exists_holds`](StanleyConj/SmoothHornFinal.lean#L60) |

Statement (S) supplies the hypothesis of the [smooth-point implication][85-smoothness].
The [Macdonald specialization][85-macdonald] gives the Jack product.
The [canonical diagram theorem](HIGHLIGHTS.md#the-canonical-stanley-diagram)
selects a particular diagram for every such triple and determines all
[common hook counts](#canonical-hook-counts).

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
Equivalently, there is exactly one LR tableau of shape $\lambda/\mu$ and
content $\nu$. [`honeycomb_formula_of_unique_tableau`](StanleyConj/HoneycombProduct.lean#L169)
takes that hypothesis directly.
[`UnionCorr.StanleySmooth.Honeycomb.Cuts.common_iff`](StanleyConj/HoneycombCuts.lean)
characterizes all such diagrams by rational row codimensions from any
tree of boundary cuts. The calculation needs no child LR coefficients.
The [proof outline](notes/stanley_honeycomb_formula.md#lean-proof-status)
includes the two-center lift and independence of the cuts and padding.

[`UnionCorr.StanleySmooth.armLegCount_eq_of_macPair_eq_value`](StanleyConj/SmoothArmLeg.lean#L220)
proves necessity from the Macdonald identity without admissions.
[`UnionCorr.StanleySmooth.canonical_arm_leg_counts`](StanleyConj/SmoothArmLeg.lean#L268)
proves existence and the converse using the [five published inputs](HIGHLIGHTS.md#stanleys-conjecture-85)
of the multiplicity-one proof.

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

### Polynomiality and integrality of the pairings

For every triple of partitions, the integral Jack pairing belongs to `ℤ[α]` and the integral
Macdonald pairing belongs to `ℤ[q,t]`. The Ben Dali–D'Adderio normalized Macdonald pairing is
a polynomial over `ℚ` in `α = (1 − q)/(1 − t)` and `γ = t − 1`. Setting `γ = 0` in this
polynomial gives the integral Jack pairing. These Lean theorems have **no `sorry` dependencies**.

| Result | Lean declaration |
| --- | --- |
| Integral Jack pairing over `ℤ[α]` | [`SymFun.jackPair_integral`](StanleyConj/JackIntegrality.lean#L132) |
| Integral Macdonald pairing over `ℤ[q,t]` | [`SymFun.macPair_integral`](StanleyConj/MacPairIntegral.lean#L256) |
| Rational polynomiality in the normalized parameters and the Jack specialization | [`SymFun.bddPair_polynomial_with_jack_specialization`](StanleyConj/BddPairPolynomial.lean#L166) |

[Proof outlines and the classical integrality argument](HIGHLIGHTS.md#polynomiality-for-all-triples).

## Rectangular Jack pairings and unions

For rectangular output, the Jack pairing is nonzero exactly when the two inputs are rotated
complements in that rectangle. Cai and Jing's Theorem 4.7 gives the pairing as a product of
hooks. Alexandersson and Mickler's Theorem 1.6 gives explicit Stanley diagrams for the same
pairing. When the output is the union of the first input with a rectangle, Corollary 3.6 reduces
the coefficient to a rectangular coefficient times an exterior hook factor. Theorem 1.7 gives
the corresponding weight-zero diagram. These Lean theorems have **no `sorry` dependencies**.

[<img src="docs/rectangular-union.svg" alt="Rotating the four added boxes in the window gives the second input (2,1,1)" width="480">](HIGHLIGHTS.md#a-two-column-window)

| Published result | Lean declaration |
| --- | --- |
| Cai–Jing, Theorem 4.7 | [`cai_jing_1108_2007v2_thm_4_7_rectangular_pairing`](StanleyConj/CaiJingRectangle.lean#L548) |
| Alexandersson–Mickler, Theorem 1.6 | [`alexandersson_mickler_2309_13870v3_thm_1_6_rectangular_diagram`](StanleyConj/AlexanderssonMicklerRectangle.lean#L193) |
| Alexandersson–Mickler, Corollary 3.6 | [`alexandersson_mickler_2309_13870v3_cor_3_6_rectangular_union`](StanleyConj/AlexanderssonMicklerUnion.lean#L237) |
| Alexandersson–Mickler, Theorem 1.7 | [`alexandersson_mickler_2309_13870v3_thm_1_7_rectangular_union`](StanleyConj/AlexanderssonMicklerUnion.lean#L316) |

[Rectangular output, hook conventions, and citations](HIGHLIGHTS.md#jack-pairings-with-rectangular-output).
[Rectangular union and windowing](HIGHLIGHTS.md#union-with-a-rectangle).

## Shifted Jack coefficients

The [shifted strong Stanley theorem](StanleyConj/ShiftedStrongStanley.lean)
proves [Alexandersson–Mickler, v3, Conjecture 4.1](https://arxiv.org/pdf/2309.13870v3#page=23)
with the monic product convention. Its [seven published inputs](notes/progress/shifted_strong_stanley.md#published-inputs)
include the five used for ordinary Stanley 8.5.
The [normalization proof](StanleyConj/ShiftedNormalization.lean) explains
the two distinct input factors in the denominator and checks a counterexample
to the repeated factor in the displayed change of basis.

| Result | Scope |
| --- | --- |
| [Shifted Schur classification](StanleyConj/ShiftedSchurCut.lean) | At positive defect, multiplicity one is equivalent to defect one with a common removable box and ordinary multiplicity one after deleting it. |
| [Shifted Jack deletion](StanleyConj/ShiftedJackCut.lean) | The pairing identity holds for every multiplicity at defect one with a common removable box. |
| [Simultaneous prescription](StanleyConj/ShiftedAssignment.lean) | At ordinary multiplicity one, the hooks in the row and column of any common addable box can be prescribed in a single Jack and Macdonald diagram. |
| [Laurent integrality](StanleyConj/ShiftedJackMain.lean) | Two proofs for every triple, with disjoint cited inputs. General coefficientwise nonnegativity remains open. |

## Shifted Macdonald coefficients

The normalized shifted Macdonald multiplication coefficients belong to `ℚ[q±¹, t±¹]`.
For a one-box pivot in any one of the three partitions, the coefficients agree modulo the
shared hook after the power-of-`t` normalization in Theorem 2. Theorem 3 proves that the
shift map preserves the Laurent coefficient lattice in both directions. These results have
**no `sorry` dependencies**.

[<img src="docs/pivot.svg" alt="The bottom-left hook is shared by (3,2,1) and (2,2,1,1) after moving one box" width="410">](HIGHLIGHTS.md#a-pivot-at-the-petersen-triple)

[Worked example with the shared hook](HIGHLIGHTS.md#a-pivot-at-the-petersen-triple).
[Laurentness][shifted-laurent], [pivots in `μ`][pivot-mu], [in `ν`][pivot-nu],
[and in `λ`][pivot-lambda], and [the Laurent shift isomorphism][shift-iff].

[R. Mickler, *Congruences of shifted Jack Littlewood–Richardson coefficients*][congruences],
v3, Theorems 2 and 3. [Normalization and congruence formulas](HIGHLIGHTS.md#macdonald-laurent-and-pivot-congruences).

## The Petersen sum

At the base triple `((2, 1), (2, 1); (3, 2, 1))`, Mickler’s 26 Petersen diagrams give the integral
Jack pairing. Lean also verifies the Macdonald sum on the same diagrams, with Laurent
coefficients and the diagram-weight factor in the substitution `t = s²q`.

[<img src="docs/petersen.svg" alt="Ten vertices and fifteen edges specify the flips of the reference diagram" width="420">](HIGHLIGHTS.md#micklers-26-term-petersen-sum)

Both base-triple identities are **proved without `sorry`**. The general seven-parameter
window identity is stated in Lean and remains open. The [13-box example](HIGHLIGHTS.md#a-window-with-13-output-boxes)
has an exact Sage check.

[<img src="docs/staircase-window.svg" alt="The twelve marked cells in the larger triple correspond to the staircase core" width="420">](HIGHLIGHTS.md#a-window-with-13-output-boxes)

[`MacStanleySums.C2.jackPair_eq_petersenJackValue`][petersen-jack] and
[`MacStanleySums.C2.phiPetersen_represents`][petersen-macdonald].

[R. Mickler, *The Stanley conjecture revisited*][revisited], v3, Equation (48),
and [*Hidden Structure of Jack Littlewood–Richardson Coefficients*][hidden], v1, Observation 1.9,
Equation (15). [Formula, diagram conventions, and the window family](HIGHLIGHTS.md#micklers-26-term-petersen-sum).

## Union correspondence and geometric symmetry

### Tangent-cone formulas

For every size-matched triple of partitions, the integral Jack pairing agrees with a signed,
specialized multidegree of the tangent cone to the union correspondence in the tangent space
of the ambient product at the corresponding fixed point. [`UnionCorr.unionJack`][union-jack]
uses **two admissions**. Both include arguments from Appendix A of the union note, for the
product of stratum classes and the translation of Nakajima's fixed-point formula.
[Tangent-cone formulas and sources](HIGHLIGHTS.md#the-geometry-the-union-correspondence).
[Two examples with explicit tangent equations](notes/fk_to_claim_k.md#example-with-a-positive-sign).

### The K-theoretic product identity

[Statement F_K][fk-theorem] says that the normalized fixed-point map takes convolution
along the union correspondence to multiplication of symmetric functions. It holds for
every Macdonald family and all finitely supported classes. At matching sizes,
[`UnionCorr.coefK_eq_shiftedLR`][fk-coefficient] identifies the geometric coefficient
with the top-degree coefficient in the shifted integral Macdonald product.

The proof uses **two cited results** from Haiman. Flatness of the ordered cover
enters the [Tor comparison][fk-comparison]. The monomial fibre character gives
the symmetric-function evaluation. Lean proves the [smoothness criterion for
the ambient chart](StanleyConj/WGASmoothAtRegular.lean) without admissions.
The [pointwise comparison][fk-pointwise] converts equality of these traces into
equality of coefficients. See the [proof map](notes/haiman_isospectral_product.md#proof-map-for-statement-f_k)
and [citations](notes/haiman_isospectral_product.md#published-inputs).
The Lean links in this subsection use the current checkout.

Lean proves [the equivalence][fk-iff] of F_K with Claim K and off-union vanishing
without `sorry`. [`UnionCorr.unionMacAll`][fk-all] gives the tangent-cone formula
at all matching triples and [`UnionCorr.unionMac`][union-mac] restricts it to the
correspondence. [`UnionCorr.offUnionVanish`][union-vanish] uses the same two
cited inputs, through the ordered resolution and the Hall pairing. Off the
correspondence the derived fibre vanishes, so the finite-jet calculation is unnecessary.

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
| [Ben Dali and D’Adderio][bdd], §5.2.2, Conjecture 3 | [Nonnegativity of the normalized Macdonald pairings in the prescribed parameters][bdd-open], [proof for the hook family](#macdonald-nonnegativity-for-the-hook-family) and [rational polynomiality](#polynomiality-and-integrality-of-the-pairings) |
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
[85-macdonald]: StanleyConj/MacStanleyC1.lean#L257
[85-smoothness]: StanleyConj/StanleySmoothFinal.lean#L85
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
[fk-iff]: StanleyConj/TangentSpaceProof.lean#L562
[fk-comparison]: StanleyConj/UnionFKJetComparison.lean#L122
[fk-pointwise]: StanleyConj/UnionFKDerivedRestriction.lean#L142
[fk-theorem]: StanleyConj/UnionFKTheorem.lean#L97
[fk-coefficient]: StanleyConj/UnionFKTheorem.lean#L46
[fk-all]: StanleyConj/UnionFKTheorem.lean#L57
[union-mac]: StanleyConj/UnionFKTheorem.lean#L67
[union-vanish]: StanleyConj/UnionFKOffUnion.lean#L95
[weyl-mdeg]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/GenGeometricWeyl.lean#L575
[weyl-frame]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/ZetaStanleyChambers.lean#L50
[weyl-case2]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/Case2GeometricWeyl.lean#L50
[83-all]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/Conjectures.lean#L75
[85-statement]: StanleyConj/Conjectures.lean#L84
[bdd-open]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/Conjectures.lean#L126
[structure-open]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/Conjectures.lean#L136
[petersen-window]: https://github.com/ryanmickler/StanleyConjecture/blob/7c26c592cb0cdaf394a5ed26916effe068e9b118/StanleyConj/S6MicklerWindows.lean#L138
