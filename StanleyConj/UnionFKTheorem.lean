import StanleyConj.TangentSpaceProof
import StanleyConj.UnionFKHaiman
import StanleyConj.UnionFKProductIdeals
import StanleyConj.UnionFKDiagonal
import StanleyConj.UnionFKOffUnion
import StanleyConj.UnionFKJetComparison

/-!
# Statement F_K and Claim K

For finitely supported classes on Young diagrams, the normalized fixed-point
map takes convolution along the union correspondence to ordinary multiplication
of symmetric functions. This is the K-theoretic form of Grojnowski's union theorem
(I. Grojnowski, *Instantons and affine algebras I: the Hilbert scheme and vertex
operators*, Math. Res. Lett. 3 (1996), 275–291, §3, Theorems 2 and 7), and the result
is his. See `union_correspondence_note.tex` (commit `a0b4982`),
Appendix C, Proposition C.2 and Appendix F, Theorem F.2 and Corollary F.3.

## Two computations of the same character

Fix a triple with matching sizes and nonempty inputs. The ordered dual
complex resolves the local union ring even at a collision. Its Euler
character has two descriptions.

* **Geometry.** `UnionResolutionChart.torEuler_mul_kTS` applies the same
  differences to the jet traces of the union and the ambient chart.
  The resulting numerators differ by the Tor character.
  `UnionResolutionChart.torEuler_eq_corrRestrK` cancels the nonzero
  ambient factor. This argument uses no smoothness of the union.
* **Symmetric functions.** `coefK_eq_shiftedLR_of_tor_restriction` uses
  the Hall pairing and Haiman's monomial fibre formula to convert the
  character equality into the top-degree shifted coefficient identity.
  For an empty input it uses the diagonal unit calculation instead.

Below, `coefK_eq_shiftedLR` combines these two steps. Multiplication by
the output norm gives `unionMacAll`, and Proposition C.2 gives Statement
F_K. The separate proof of `offUnionVanish` in `UnionFKOffUnion` uses
only the vanishing of the derived fibre for the geometric step. The proof
in `notes/grojnowski_union/k_theoretic_union_theorem.md` gives the intermediate results.
-/

open SymFun MacCongruence
namespace UnionCorr

/-- When the output size is the sum of the input sizes, the normalized
geometric coefficient in Appendix C, Proposition C.2(ii), is the coefficient
of the shifted integral Macdonald product. This includes empty inputs and
points outside the union. Equality in lower degrees is not asserted. -/
theorem coefK_eq_shiftedLR {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    {μ ν lam : YoungDiagram} (hs : lam.size = μ.size + ν.size) :
    FKProofs.coefK μ ν lam = d μ ν lam := by
  obtain ⟨φ⟩ := nonempty_complexMacdonaldEmbedding
  exact coefK_eq_shiftedLR_of_tor_restriction φ hJs hd hs fun U => U.torEuler_eq_corrRestrK φ

/-- Claim K at every matching triple, with no incidence hypothesis
(`union_correspondence_note.tex`, Corollary F.3, commit `a0b4982`).
Multiplying the coefficient by the output norm recovers the
Macdonald coefficient. Clearing the ambient factor gives the cone formula. -/
theorem unionMacAll : UnionMacAll := by
  intro P hP μ ν lam hs
  obtain ⟨Js, hJs⟩ := exists_isShiftedMacJ
  obtain ⟨d, hd⟩ := exists_isShiftedLR hJs
  rw [macPair_eq_shiftedLR_mul_norm hP hJs hd hs, ← coefK_eq_shiftedLR hJs hd hs]
  exact FKProofs.coefK_mul hs (tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly μ ν lam hs)

/-- Claim K on the union correspondence (equation (2.2) of the note).
Restricting `unionMacAll` to the incidence locus keeps the same Macdonald coefficient
and tangent-cone normalization at `(u,v) = (q,t⁻¹)`. -/
theorem unionMac : UnionMac :=
  fun P hP μ ν lam hs _ => unionMacAll P hP μ ν lam hs

/-- **Statement F_K**, the K-theoretic form of Grojnowski's union theorem. For any
Macdonald family at `(q,t)` and any finitely supported classes `a` and `b` on Young
diagrams, `toSymK P (corrProdK a b) = toSymK P a * toSymK P b`.

**Attribution.** The result is Grojnowski's. I. Grojnowski, *Instantons and affine
algebras I: the Hilbert scheme and vertex operators*, Math. Res. Lett. 3 (1996), 275–291,
§3, Theorems 2 and 7, announces without proof that the class of the union correspondence
defines a product on the cohomology of the Hilbert schemes, and that the Fock space
identification takes it to multiplication of symmetric functions. This theorem is its
form in equivariant K-theory.

**Source of the K-theoretic statement and its proof.** Our unpublished
`stanley/hidden_structure_2/union_correspondence_note.tex`,
Appendix C, equation (C.4) and Proposition C.2 (7–8 December 2026),
and Appendix F, Theorem F.2 (commit `a0b4982`, 9 December 2026).
See also `positivity_notes.md`, §75, Theorem 75.5 (9 December 2026).

**Conventions.** The note works in two fixed input degrees. Here finite
support gives the direct sum over all degrees. The restriction vanishes
unless the output size is the sum of the two input sizes. At matching
size `N`, `corrProdK` includes the factor `(t/q)^N` and divides by both
input Euler factors. The dual class `corrRestrK` is the union tangent-cone
numerator divided by the ambient tangent numerator at `(q,t⁻¹)`.
The fixed class `fixedClassK λ` has value `eulerK λ` at `λ` and maps to
`normK λ • macJ macQ macT P λ`.

**Published inputs.** Haiman, *Hilbert schemes, polygraphs and the Macdonald
positivity conjecture* (2001), arXiv:math/0010246v2, Theorem 1 and §5.1,
p. 57, supply ordered-cover flatness. Section 3.9, equations (53), (55)–(56)
and Theorem 2, pp. 22–23, supply the monomial fibre character. These are the two
admissions. `WGASmoothAtRegular` proves the smooth neighborhood result
at a regular closed point (Stacks Project, Lemma 10.140.2, (1) ⇒ (4)).
The proof establishes the comparison
with the normalized tangent-cone class by finite jets, including at
collisions, without assuming smoothness of the union. -/
theorem union_correspondence_k_product_eq_macdonald_j_product_holds :
    union_correspondence_k_product_eq_macdonald_j_product :=
  (union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_at_every_triple_holds
    (tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly)
    macdonald1995_vi_eq_6_19_norm_formula_holds).mpr unionMacAll

end UnionCorr
