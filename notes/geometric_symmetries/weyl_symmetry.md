# Weyl symmetry of the tangent cones and Stanley sums

This note lists the Lean results on the symmetry groups of the tangent cones of the union
correspondence, on the invariance of their multidegrees and K-polynomials, and on the passage
from Jack to Macdonald polynomials. The guide summarizes them in
[Geometric symmetries](../../HIGHLIGHTS.md#geometric-symmetries).

## The symmetry groups

The tangent cone of $𝔏$ at a torus-fixed point $I_{T}$ is the zero set of a homogeneous
ideal, the cone ideal, in coordinates on which the torus acts diagonally. The vertex of a cone
is the linear subspace of the vectors by which translation preserves its ideal. Three groups of
symmetries of the cone ideal appear below. Their definitions are those of §58.1 of our
unpublished positivity notes.

* The **geometric symmetry group** is the group of invertible linear maps of the ambient
  space that preserve the cone ideal.
* Fix a subgroup of diagonal matrices in the geometric symmetry group. The **geometric Weyl
  group** is the normalizer of this subgroup in the geometric symmetry group modulo its
  centralizer.
* A **frame** pairs the coordinates, two for each box of the triple, and marks one
  coordinate of each pair as upper. The **Weyl symmetry group** of a frame consists of the
  permutations of the coordinates that come from monomial symmetries of the cone and
  preserve the pairs.

[`GenGeometricWeyl.lean`](../../StanleyConj/GenGeometricWeyl.lean) proves that when the diagonal
subgroup has distinct characters on distinct coordinate lines, every element of its
normalizer is monomial, that is, a permutation matrix times a diagonal matrix. The action
on characters by inverse conjugation permutes the characters of the coordinates as the
element permutes the coordinate lines. For the full diagonal subgroup, the geometric Weyl
group is therefore isomorphic to the group of coordinate permutations of monomial
symmetries. The Weyl symmetry group of a frame is the subgroup of these permutations that
preserve its pairs ([`frameSymmEquiv`](../../StanleyConj/GenStanleyChambers.lean)). With a
compatible action on the weight lattice, Lean proves that the specialized multidegree is
invariant ([`UnionCorr.MonSymm.specialize_mdeg_invariant`](../../StanleyConj/GenGeometricWeyl.lean#L575))
with no assumption on the shapes of the partitions.

For $\nu=(2,1^k)$ and $\lambda/\mu$ a vertical strip in $n$ columns, write $C$ for the
Littlewood–Richardson coefficient $c_{T}$. Then $C=n-1$. The matrix variety of this family
has coordinates indexed by the rows and columns of an $n\times n$ lattice
([the lattice of boxes](hook_matrix_cone.md#6-the-lattice-of-boxes)). The torus of the triple acts on them through
characters assigned to the rows, the columns and one further character $\beta$. Our
unpublished report *The lattice group and the zeta characters from the tangent cone of the
union correspondence* (8 December 2026) calls these the **zeta characters** of the triple.

| Triple | Proved in Lean | Not proved in Lean |
|---|---|---|
| ν = (2,1^k), λ/μ a vertical strip in three columns, C = 2 | The matrix cone is the cone over Gr(3,6). The exterior cube of `GL₆` and the signed Plücker duality preserve it. The kernel of `GL₆` acting on the exterior cube consists of the scalar cube roots of unity. Both the full diagonal subgroup and the diagonal torus of the exterior cube give the geometric Weyl group `S_6 × Z_2`. The Weyl symmetry group of the Plücker frame, which pairs the coordinates of complementary subsets, is the whole of this group, and its action on characters is a substitution of the zeta characters. See [`S6GeometricWeyl.lean`](../../StanleyConj/S6GeometricWeyl.lean), [`S6ExteriorTorus.lean`](../../StanleyConj/S6ExteriorTorus.lean) and [`frameSymmC2`](../../StanleyConj/S6StanleySums.lean). | That these maps generate the whole geometric symmetry group, a linear form of Chow's theorem in Plücker coordinates (`PluckerLinearClassification`). |
| ν = (2,1^k), λ/μ a vertical strip in n ≥ 4 columns, C = n − 1 | [`stripGSGEquivOfCoeff`](../../StanleyConj/ZetaStripGSG.lean) identifies the geometric symmetry group of the matrix cone over ℂ. The formula is in [the note on the matrix cone](hook_matrix_cone.md). For the matrix cone, the geometric Weyl group of the full diagonal subgroup and the Weyl symmetry group of the lattice frame, which pairs the entry `A_ij` with `B_ji` and the pivot coordinate a with b, both equal `(S_n × S_n) ⋊ Z_2`. The involution exchanges the two permutation factors. The matrix variety has the same monomial permutations. [`UnionCorr.WeylInv.latticeGroupY_le_frameSymm`](../../StanleyConj/ZetaStanleyChambers.lean#L50) shows that row permutations, column permutations and transposition preserve the pairs of the lattice frame. The class of the product ab of the two pivot coordinates is nonzero and has square zero. See [`ZetaStripWeyl.lean`](../../StanleyConj/ZetaStripWeyl.lean) and [`ZetaStripQuadrics.lean`](../../StanleyConj/ZetaStripQuadrics.lean). The action preserves the specialized cone factor. When transformed zeta characters are those of a triple of the family, they determine the parameters of that triple uniquely. | The identification of the tangent cone of a general triple with the matrix cone uses the germ comparison of our unpublished KTT note (Theorem 2.3). The theorem for the family does not assert that every transform of the zeta characters comes from a triple. |
| ((3,2,1),(2,2);(4,3,2,1)), which our notes call CASE2 | Our positivity notes (§58.10) propose a model of the tangent cone modulo its vertex: the ideal of 67 explicit quadratic forms in 32 coordinates. Its geometric Weyl group and Weyl symmetry group are the Weyl group of type `D_6`, of order 23,040 ([`UnionCorr.Case2.case2GeometricWeyl_card`](../../StanleyConj/Case2GeometricWeyl.lean#L50)). Each coordinate is labelled by an even subset of a six-element set. The action on these labels is a substitution of the zeta characters and preserves the specialized cone class. The zeta characters proposed in the notes determine the six parameters of a proposed family of triples that contains this one. See [`Case2GeometricWeyl.lean`](../../StanleyConj/Case2GeometricWeyl.lean) and [`frameSymmCase2`](../../StanleyConj/Case2StanleySums.lean). | That this model is the tangent cone modulo its vertex, and that a family of triples realizes the proposed characters. |

## Three columns

For $\nu=(2,1^k)$ and $\lambda/\mu$ a vertical strip in three columns, the matrix variety of
the geometric proof of Conjecture 8.3 is the cone over Gr(3,6). Its multidegree, `classP 3` in
Lean, is invariant under the $`S_6\times ℤ_2`$ substitutions of its six weight generators. In
the factorization of the Jack pairing in that proof
([the L family](../../HIGHLIGHTS.md#the-l-family)), the factor $`P_C`$ is this multidegree
evaluated at the weights of the triple. It therefore agrees for triples whose weights are
related by these substitutions. Both statements are proved without `sorry`. Neither asserts
invariance of the full Jack coefficient ([`S6WeylInvariance.lean`](../../StanleyConj/S6WeylInvariance.lean)).

## Weyl invariance in K-theory

[`GenGeometricWeyl.lean`](../../StanleyConj/GenGeometricWeyl.lean) proves that a monomial symmetry
with a compatible automorphism of the weight lattice fixes the `K`-polynomial coefficient by
coefficient under reindexing. Consequently the evaluated `K`-polynomial is invariant under
the induced action on character specializations. Neither result uses `sorry`.

Here and in the next section, the **normalized Macdonald
coefficient** (`normalizedMacPair`) is the Macdonald coefficient divided by the sign and
monomial of Claim K. It is not the normalization of Ben Dali and D'Adderio in
[the conjectures](../../HIGHLIGHTS.md#the-conjectures). The **relative cone `K`-polynomial** is the
specialized `K`-polynomial of the tangent cone divided by that of the tangent space of the
chart (`corrRestrK`). [`UnionMacWeyl.lean`](../../StanleyConj/UnionMacWeyl.lean) identifies the two.
Suppose that two triples with $|\lambda|=|\mu|+|\nu|$ have relative cone `K`-polynomials
given by the same model at characters related by its Weyl group. Then their normalized
Macdonald coefficients agree. There is no hypothesis on hooks or chambers. The comparisons with the model
and Claim K for all triples (`UnionMacAll`) are explicit hypotheses. The library's proof of
Claim K for all triples uses [the K-theoretic Grojnowski union theorem](../grojnowski_union/k_theoretic_union_theorem.md)
with its two cited inputs.

## From Jack to Macdonald

These statements do not restrict the shapes of the input partitions. They use the frames
and Weyl symmetry groups [defined above](#the-symmetry-groups). The **frame
torus** of a frame acts on the upper coordinate of each box by a character $t_b$ and on the
other coordinate by $c-t_b$, with one character $c$ common to all boxes. A chamber is a
class of generic weights with the same initial ideal of the cone
([the chambers for C = 2](c2_chambers.md)).

| Result | Lean status |
|---|---|
| Evaluation at chambers and transport by the Weyl symmetry group | [`GenStanleyChambers.lean`](../../StanleyConj/GenStanleyChambers.lean) proves that the Weyl symmetry group reindexes the `K`-polynomial of the initial ideal in the grading of the frame torus. After specialization to a coarser grading that contains the scalings, every chamber gives the same `K`-polynomial. [`UnionMacWeyl.lean`](../../StanleyConj/UnionMacWeyl.lean) identifies that `K`-polynomial with the normalized Macdonald coefficient, assuming Claim K and the comparison with the relative cone. No Stanley expansion is needed. |
| Schur normalization of Stanley sums (Mickler, Proposition 2.13 of `wall_factorization_2.tex`) | [`MacStanleySchur.lean`](../../StanleyConj/MacStanleySchur.lean) sets `t = s² q` and takes the constant term in `q`. The two weight-shifted Laurent sums of an inversion-symmetric representing sum both equal the Schur LR coefficient. Differentiation at `s = 1` gives the weight-zero condition for every Stanley sum that represents the pairing. |
| The exterior factor of the window germ theorem | [`WindowMac.lean`](../../StanleyConj/WindowMac.lean) proves that, given the window germ theorem for tangent cones and Claim K, the normalized Macdonald coefficient is a ratio of the Euler factors of the two ambient weight sets of that theorem. The ratio includes the character of the shift of rows after empty rows are deleted. Common factors are cancelled in the grading refined by the total degree, before evaluation. The theorem needs that no weight of the remaining denominator restricts to the trivial character of the two-dimensional torus. Lean proves the window germ theorem for tangent cones with one admitted result for [nested pairs in charts](../../StanleyConj/WGANested.lean), and proves Claim K from the K-theoretic Grojnowski union theorem. [`WindowDEval.lean`](../../StanleyConj/WindowDEval.lean) also proves three identities of §65 of our positivity notes for the hook factors of windowing as identities of rational functions in ε₁ and ε₂: invariance under translation, the case of a connected strip, and Proposition 65.2 of the notes. |
| Pivot congruences | [`UnionMacWalls.lean`](../../StanleyConj/UnionMacWalls.lean) derives the congruences for the ordinary Macdonald coefficient from the shifted congruences of *Congruences* by taking top homogeneous parts. Under Claim K it gives the corresponding congruences for the relative cone `K`-polynomials. The geometric route instead assumes that the cone classes are the restrictions to the projective line of the pivot ([`wallConeK_pivot_of_edge`](../../StanleyConj/UnionMacWalls.lean#L303)). On paper this follows from the edge lemma for that line and the restrictions of the class of the structure sheaf of the union to the fixed points (union note, appendix on the pivot congruences). Lean computes these restrictions at matching triples with nonempty inputs as alternating Tor characters ([`UnionCorr.UnionResolutionChart.torEuler_eq_corrRestrK`](../../StanleyConj/UnionFKJetComparison.lean#L123), given Haiman's Theorem 1). No published proof of this K-theoretic restriction at these points was found. The specialization and the determinant correction are proved. The extension to higher cyclotomic factors assumes a geometric congruence for the fixed components. The four wall identities for the `K`-polynomials of the two lattice varieties of the L family (positivity notes, Proposition 17.3) are separate identities of the cone model ([`GeoKWalls.lean`](../../StanleyConj/GeoKWalls.lean)). |
| Obstruction to expansions in the frame torus | [`MacStanleySums.lean`](../../StanleyConj/MacStanleySums.lean) proves that, after a monomial shift, an expansion with one hook per box in the characters of the frame torus allows only two consecutive exponents of each box character. Three distinct exponents, or two exponents that differ by at least two, rule out such an expansion. Exact computations find these obstructions in the representative chambers of the five orbits with edges for C = 2 ([below](c2_chambers.md)) and in the 250 representatives of a chamber walk for ((3,2,1),(2,2);(4,3,2,1)). The computations of exponents are not Lean proofs about those initial ideals. |

The Jack dimension criterion
([`FrameSums.degeneration_nonneg_of_dim_eq`](../../StanleyConj/GenStanleySumsConj.lean)) has no
hypothesis on the shapes of the partitions. It requires a positively graded homogeneous
prime ideal, a chamber, and that the sum of the two section dimensions equals the dimension
of the cone. This is a multidegree result and uses the positivity theorem of Knutson
and Miller for multidegrees, which Lean proves. The chamber `K`-polynomial includes intersection data absent from the
top-dimensional cycle, so this argument gives no general Macdonald positivity theorem. The
obstruction above concerns expansions in the characters of the frame torus, whose grading is
finer than that of the torus of the triple. It does not rule out Macdonald hook identities
at the characters of an individual triple.
