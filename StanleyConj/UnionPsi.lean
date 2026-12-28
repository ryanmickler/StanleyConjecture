import StanleyConj.UnionGrojnowskiProofs

/-!
# Statement F through the classes `[𝔑_κ]`: the algebra of Appendix A

This file defines the map `Ψ` from symmetric functions to classes on the Hilbert schemes of points
of the plane, by `Ψ(p_d) = ∏_k d_k! · [𝔑_d]`, and states the two inputs of the note's proof of
Statement F. Theorem A.2 of the note gives the product of stratum classes, from which
`StatementFPsi` follows. Theorem A.6 is the fixed-point identity, which translates Nakajima's
theorem. `UnionPsiProofs.lean` deduces Statement F and the Jack equality from them. The two inputs
are not proved in Lean and are hypotheses of these deductions. The library proves the Jack equality
(`unionJack`) and Statement F (`statementF`) without them, as limits of Claim K
(`UnionJackFromFK.lean`). Everything is in the localized model of `UnionGrojnowski.lean`, at
`ε₁ = α`, `ε₂ = -1`.

**Sources.**
* `union_correspondence_note.tex` (version of 7 December 2026, "the note" below), ours and
  unpublished: Appendix A (Theorem A.2, Corollary A.3, Proposition A.5, Theorem A.6,
  Corollary A.7) and Example 2.5.
* H. Nakajima, *More lectures on Hilbert schemes of points on surfaces*, arXiv:1401.6782v1,
  Theorem 3.18 and Corollary 3.20, after W.-P. Li, Z. Qin and W. Wang, *The cohomology rings of
  Hilbert schemes via Jack polynomials*, arXiv:math/0411255v1, which is [17] of Nakajima's paper.
* I. Grojnowski, *Instantons and affine algebras I: the Hilbert scheme and vertex operators*,
  Math. Res. Lett. 3 (1996), Theorem 2 (the Hopf algebra structure), for the product `⋆` of the
  classes.
* K. Costello and I. Grojnowski, *Hilbert schemes, Hecke algebras and the Calogero–Sutherland
  system*, arXiv:math/0310189v1, §6.1 (p. 17) and Theorems 6.1.1 and 6.1.2 (p. 18), for the
  symmetric algebra product for smooth connected projective surfaces.
* S. Mozgovoy, *Refined b-conjecture, Hurwitz theory and Hilbert schemes*, arXiv:2612.06115v1,
  proof of Theorem 1.4 (p. 8), uses the equivariant product of Nakajima monomials.

**The classes `[𝔑_κ]`.** For a partition `κ`, here in multiplicity form `d : PowType` (`d k` parts
equal to `k`), `𝔑°_d` is the set of the subschemes `ξ_1 ⊔ … ⊔ ξ_ℓ`, with `ξ_i` of length `κ_i`
supported at one point, these points being pairwise different, and `𝔑_d` is its closure.
* In the chart `U_λ`, `𝔑°_d` is the set of the chart points whose ideal is the intersection of
  ideals `J_i` of colengths `κ_i` with radicals the maximal ideals of pairwise different points
  (`NSet`).
* The restriction of `[𝔑_d]` to `I_λ` is, by property (C4) of the note (§1: the restriction of
  a class to a fixed point is the class of the tangent cone there), the class of the tangent
  cone of the closure of `NSet d λ` in the chart, divided by the class of the tangent space of
  the chart (`NLoc`, built from `localClass`). Property (C4) is D. Anderson and W. Fulton,
  *Equivariant Cohomology in Algebraic Geometry*, Cambridge Stud. Adv. Math. 210, 2024, §17.4,
  Proposition 4.1, applied to the closed subvariety `𝔑_d` of the smooth `H_{|d|}` (see
  `UnionGrojnowski.lean` for the hypotheses and the check).

**The statements.**
* `costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes` (Theorem A.2):
  `[𝔑_d] ⋆ [𝔑_e] = ∏_k binom(d_k + e_k, d_k) · [𝔑_{d+e}]`. The note proves this identity by
  a dimension count in equivariant Chow groups. Its Proposition A.5 then uses the single-part
  case to identify Nakajima monomials with factorial multiples of the stratum classes.
* `StatementFPsi` (Corollary A.3, Statement F): `Ψ(f g) = Ψ(f) ⋆ Ψ(g)` and `Ψ(1) = [H_0]`, where
  `Ψ(p_d) = ∏_k d_k! · [𝔑_d]` (`psiMap`).
* `nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi` (Theorem A.6):
  `Ψ(J^λ) = [I_λ]` with `J^λ = ε₂^{|λ|} ς(J_λ)`, `ς(p_k) = ε₁ p_k`, `α = -ε₁/ε₂`. At `ε₁ = α`,
  `ε₂ = -1` this is `Ψ((-1)^{|λ|} ς(J_λ)) = [I_λ]` with `ς(p_k) = α p_k` (`sigmaA`). It is
  Nakajima's theorem (arXiv:1401.6782v1, Theorem 3.18 and Corollary 3.20, after Li, Qin and Wang)
  read through the note's dictionary, which uses the note's Proposition A.5 (creation operators).
  As evidence, the theorem in this form is checked by computer for all partitions of size at most
  `4`: the restrictions of the classes `[𝔑_μ]` to the fixed points, computed as classes of tangent
  cones in charts, agree with the Jack functions (`union_correspondence_note.tex`, Appendix A).

**What is proved** (in `UnionPsiProofs.lean`):
* Corollary A.3 from Theorem A.2: `psiMap_mul` (the factorial identity
  `d! e! binom(d + e, d) = (d + e)!` and bilinearity), `psiMap_one` (`Ψ(1) = [H_0]`, computed in
  the chart of `H_0`, which has no coordinates), and `statementFPsi_of_GrojnowskiProduct`. These
  use no `sorry`.
* Corollary A.7 from Corollary A.3 and Theorem A.6: `statementFBasis_of_psi`, which is our
  `StatementFBasis`.
* With the links of `UnionGrojnowskiProofs.lean`: Theorem A.2, Theorem A.6 and
  `TangentSpaceNonzero` give the Jack equality `UnionJack`, equation (2.1) of the note
  (`unionJack_of_GrojnowskiProduct`).

A check by hand: `[H_1] ⋆ [H_1] = 2 [H_2]` is Grojnowski's product for `d = e = (1)`. At
`λ = (2)` the localized product is `[𝔏]|_{((1),(1);(2))} / e_{(1)}² = 2α² / α² = 2`, by
Example 2.5 of `union_correspondence_note.tex`.
-/

open MvPolynomial SymFun

namespace UnionCorr

noncomputable section

/-! ## Classes of subsets of one chart -/

/-- The weights of the chart `U_μ` with the total degree, a positive grading. -/
def wC' (μ : YoungDiagram) (v : ChartVar μ) : TBasis →₀ ℤ :=
  chartWt μ v + Finsupp.single .deg 1

/-- The restriction to `I_μ`, at `ε₁ = α`, `ε₂ = -1`, of the class of the closed subset of the
chart with ideal `J`: by (C4), the class of its tangent cone divided by the class of the tangent
space of the chart. -/
def localClass (μ : YoungDiagram) (J : Ideal (MvPolynomial (ChartVar μ) ℂ)) : RatFunc ℚ :=
  evalJack (Geo.mdeg (wC' μ) (tangentConeIdeal J)) /
    evalJack (Geo.mdeg (wC' μ) (tangentConeIdeal (chartIdeal μ)))

/-- The maximal ideal of the point `p` of the plane. -/
def ptIdeal (p : ℂ × ℂ) : Ideal Plane := Ideal.span {X 0 - C p.1, X 1 - C p.2}

/-- `𝔑°_d` in the chart `U_κ`: the chart points whose ideal is `⋂_i J_i` for finitely many ideals
`J_i` of the plane, where `J_i` has colength `n_i` and radical the maximal ideal of a point `p_i`,
the points `p_i` are pairwise different, and exactly `d k` of the colengths `n_i` equal `k`. -/
def NSet (d : PowType) (κ : YoungDiagram) : Set (ChartVar κ → ℂ) :=
  {z | IsChartPoint κ z ∧ ∃ (l : ℕ) (len : Fin l → ℕ+) (p : Fin l → ℂ × ℂ) (J : Fin l → Ideal Plane),
    Function.Injective p ∧ (∀ k : ℕ+, (Finset.univ.filter fun i => len i = k).card = d k) ∧
    (∀ i, Module.finrank ℂ (Plane ⧸ J i) = (len i : ℕ) ∧ (J i).radical = ptIdeal (p i)) ∧
    pointIdeal κ z = ⨅ i, J i}

/-- The restriction of `[𝔑_d]` to the fixed point `I_κ`, at `ε₁ = α`, `ε₂ = -1`, when `|κ| = |d|`
(the class `localClass` of the closure of `NSet d κ`), and `0` when `|κ| ≠ |d|`. -/
def NLoc (d : PowType) (κ : YoungDiagram) : RatFunc ℚ :=
  if κ.size = PowType.size d then localClass κ (vanishingIdeal ℂ (NSet d κ)) else 0

/-! ## The map `Ψ` and the automorphism `ς` -/

/-- `Ψ(f) = Σ_d [p_d] f · ∏_k d_k! · [𝔑_d]`, as restrictions to the fixed points. -/
def psiMap (f : SymFun (RatFunc ℚ)) (κ : YoungDiagram) : RatFunc ℚ :=
  (AddMonoidAlgebra.coeff f).sum fun d a => a * (d.prod fun _ m => (m.factorial : RatFunc ℚ)) *
    NLoc d κ

/-- `ς(p_k) = α p_k`, the automorphism `ς(p_k) = ε₁ p_k` at `ε₁ = α`. -/
def sigmaA : SymFun (RatFunc ℚ) →ₐ[RatFunc ℚ] SymFun (RatFunc ℚ) :=
  aeval fun k => C jackAlpha * X k

/-! ## The statements of Appendix A -/

/-- **Product of the classes of stratum closures.** Theorem A.2 of `union_correspondence_note.tex`
(7 December 2026): `[𝔑_d] ⋆ [𝔑_e] = ∏_k binom(d_k + e_k, d_k) · [𝔑_{d+e}]`, with the classes given
by their restrictions to the fixed points and `⋆` by the localization formula. Lean does not prove
this statement. It is a hypothesis of `statementFPsi_of_GrojnowskiProduct` and of the theorems
deduced from it. The library proves `unionJack` and `statementF` without it.

**Published results.** Costello and Grojnowski, [arXiv:math/0310189v1,
§6.1](https://arxiv.org/pdf/math/0310189v1#page=17), define the union correspondence on p. 17 and
state the Hopf algebra and Fock space identifications for smooth connected projective surfaces in
Theorems 6.1.1 and 6.1.2 on p. 18. Mozgovoy, [arXiv:2612.06115v1, proof of Theorem 1.4, p.
8](https://arxiv.org/pdf/2612.06115v1#page=8), uses `p_μ ⋆ p_ν = p_{μ∪ν}` for Nakajima monomials
equivariantly on smooth quasi-projective surfaces, citing Grojnowski §3. These passages give no
proof of the product identity.

**The proof in the note.** Theorem A.2 (`thm:F`, line 2642) of `union_correspondence_note.tex` (7
December 2026) proves `[𝔑_μ] ⋆ [𝔑_ν] = ∏_j binom(m_j(μ) + m_j(ν), m_j(μ)) [𝔑_{μ∪ν}]` in integral
equivariant cohomology by a dimension count in equivariant Chow groups using Briançon's theorem.
The Lean statement combines this stratum formula with its expression at fixed points via `NLoc`,
(C4) and the localization formula for `corrProd`. The cohomological statement (C4) is Anderson and
Fulton, §17.4, Proposition 4.1.

**What Grojnowski prints.** I. Grojnowski, *Instantons and affine algebras I: the Hilbert scheme
and vertex operators*, Math. Res. Lett. 3 (1996), 275–291. Page numbers are those of the journal,
read in the journal version (PDF page = printed page − 274). The text of arXiv:alg-geom/9506020v1
(25 June 1995) has the same statements with the same numbers (Theorem 2 is on its p. 7, Proposition
6 and Theorem 7 on its p. 9). The paper says of itself "which is only an announcement" (p. 275).
Setting (§3, pp. 281–282): `X` a smooth algebraic surface, `S^n X̃` its Hilbert scheme of `n`
points, `π` the map to `S^n X`. For a partition `α = (1^{α_1} 2^{α_2} ⋯)` of `n` the stratum
`S^n_α X̃ = π^{-1}(S^n_α X)` consists of the subschemes `⊕ A_{i,r}` (`1 ≤ r ≤ α_i`) with `A_{i,r}`
of length `i` supported at one point `γ_{i,r}`, the points `γ_{i,r}` distinct. `Λ_{ab}` is the
closure in `S^a X̃ × S^{a+b} X̃ × S^b X̃` of the triples `(A_1, A_2, A_3)` with `A_2` in the open
stratum and an exact sequence `0 → A_1 → A_2 → A_3 → 0`. For a cohomology theory `H` as in §2,
`S = ⊕_{n≥0} H(S^n X̃)` has the product `xy = (π_{a+b})_*((π_a, π_b)^*(x ⊗ y) · [Λ])`.
* Theorem 2 (pp. 282–283): "Equipped with this multiplication and comultiplication, S is a
  commutative and cocommutative Hopf algebra." The rest of the statement says that both
  operations are associative, adjoint for the inner product and graded commutative, and that the
  coproduct `Δ` is an algebra homomorphism. The paragraph after it (nine printed lines, p. 283)
  says that only the last assertion needs proof. Its indication of a proof is one sentence of
  about four lines, "This is easiest proved by using the stacks [S^n X] and the obvious
  correspondence between them", followed by a sentence on orbifold cohomology.
* Proposition 6 and Theorem 7 (p. 285): for `H = H^*` and submanifolds
  `Z_i` whose classes form a basis of `H^*(X, ℂ)`, the classes `r_n^{Z_i}` freely generate `S`,
  and for `X` projective `S` is a Fock space modeled on `H^*(X, ℤ)/torsion`.
No statement on the pages read (§3, arXiv v1 pp. 6–9) gives the product of the classes of the
closures of the strata `S^n_α X̃`, and these pages have no torus-equivariant statement and no
identification with symmetric functions. The note attributes Statement F (note §2, TeX line 330)
to Grojnowski: the product of Theorem 2, identified with the product of symmetric functions.

**What the later papers print.**
* Costello and Grojnowski, *Hilbert schemes, Hecke algebras and the Calogero–Sutherland system*,
  arXiv:math/0310189v1, §6.1 (pp. 17–18), for a smooth connected projective surface `X`. `E_{n,m}`
  is the closure of the triples `(a, b, c)` of subschemes with `a ∩ b = ∅` and `a ∪ b = c`, and
  `m`, `c` are the product and coproduct that it defines on `F = ⊕ H^i(Hilb^n X, ℂ)`. Theorem 6.1.1
  (Grojnowski [10]): "`m` and `c` give `F` the structure of a commutative, cocommutative graded
  Hopf algebra". Theorem 6.1.2 (Grojnowski [10], Nakajima [19]): the map `[Z_n]` induces an
  isomorphism `H^*(X, ℂ) ≅ Prim_n(F)` and "a canonical isomorphism of graded Hopf algebras
  `F ≅ F(H^*(X, ℂ)) = Sym^*(H^*(X, ℂ) ⊗ x ℂ[x])`", so that the product `m` is the product of the
  symmetric algebra. For a smooth surface that is not projective they say that the isomorphism is
  one of coalgebras, and of algebras for compactly supported cohomology. No proof is printed.
* Mozgovoy, *Refined b-conjecture, Hurwitz theory and Hilbert schemes*, arXiv:2612.06115v1
  (3 December 2026), §1.4, proof of Theorem 1.4, for a torus acting on a smooth quasi-projective
  surface. `u ⋆ v = p_{3*}([Γ] · p_1^* u · p_2^* v)` with `Γ` the closure of the graph of the
  disjoint-union map `X^{[m]} × X^{[n]} ⇢ X^{[m+n]}`. The proof cites Grojnowski §3
  ([Gro96] in the PDF, [20] in the HTML) for the symmetric algebra product under the Fock
  space identification, records `p_λ ⋆ p_μ = p_{λ∪μ}` with `p_λ = ∏ a_{−λ_i}(1) 1`, and uses
  `d_λ = p_λ / z_λ` with `z_λ = ∏ i^{m_i} m_i!`. No proof is printed. The note (§2, after
  Statement F) quotes the same passage.
The literature search of the note (§ "Literature and credits", 6 December 2026) found no proof in
print.

**Translation to the Lean statement.**
* `X = ℂ²` with its torus `T`, `H = H^*_T` localized, specialized at `ε₁ = α`, `ε₂ = -1`
  (`evalJack`).
* `d e : PowType` are the partitions `μ`, `ν` in multiplicity form (`d k` parts equal to `k`),
  `d + e` is `μ ∪ ν`, and `∏_k binom(d_k + e_k, d_k)` over the support of `d + e` is
  `∏_j binom(m_j(μ) + m_j(ν), m_j(μ))`.
* `𝔑_d` is the closure of Grojnowski's stratum `S^n_α X̃` for `X = ℂ²`, `α = d`. `NLoc d κ` is the
  restriction of `[𝔑_d]` to `I_κ`, by (C4) of the note the class of the tangent cone at `I_κ` of
  the closure of `NSet d κ` in the chart `U_κ` divided by the class of the tangent space of the
  chart, and `0` when `|κ| ≠ |d|`.
* `corrProd` is `⋆` written by the localization formula,
  `(ϑ₁ ⋆ ϑ₂)(λ) = Σ_{μ,ν} [𝔏]|_{(μ,ν,λ)} ϑ₁(μ) ϑ₂(ν) / (e_μ e_ν)`, with `[𝔏]|_{(μ,ν,λ)}` the
  class of the tangent cone `TC_T` divided by the class of `V_T` (`corrRestr`).

**Differences between the published statements and the Lean statement.**
* The cited passages concern the Hopf algebra or the Nakajima monomials. To compare the two
  products one needs `p_μ = (∏_j m_j(μ)!) [𝔑_μ]`. The note proves Theorem A.2 first.
  Proposition A.5 then uses its single-part case (lines 2824–2825) to obtain this factorial
  identity. Using that identification to derive Theorem A.2 would assume a case of A.2 itself.
* Grojnowski works with a smooth surface, projective in Theorem 7, in non-equivariant cohomology.
  Costello and Grojnowski assume a smooth connected projective surface. Mozgovoy works equivariantly
  on a smooth quasi-projective surface. Lean uses `X = ℂ²` and equivariant cohomology
  localized and specialized at `ε₁ = α`, `ε₂ = -1`.
* Grojnowski's `Λ_{ab}` has the factors in the order `(S^a, S^{a+b}, S^b)` and asks `A_2` to be in
  the open stratum. The note's `𝔏_{r,s} ⊂ H_r × H_s × H_{r+s}` is the closure of the triples
  `(I_1, I_2, I_1 ∩ I_2)` with `I_1 + I_2 = ℂ[x, y]`. The note (§2, after Definition 2.1) states
  that Grojnowski's set is dense in it, so both closures agree after reordering the factors.
* The Lean statement lives in the localized model: classes are recorded by their restrictions to
  the fixed points, computed from tangent cones in charts by (C4), and `⋆` is the localization
  formula. These are statements about restrictions, not about classes in `H^*_T`.

**Check.** Checked on 9 December 2026 by reading Grojnowski, journal PDF pp. 275, 277, 281–285
(PDF pages 1, 3,
7–11), and arXiv v1 pp. 6–9, whose
statements and numbers agree with those of the journal,
Costello–Grojnowski arXiv v1 pp. 17–19, read again on 10 December 2026,
Mozgovoy arXiv:2612.06115v1 §1.4, read on 10 December 2026 in the arXiv HTML rendering
(https://arxiv.org/html/2612.06115v1; the version of 3 December 2026), not in the local sources,
`union_correspondence_note.tex` lines 295–352 and 2525–2650, and the Lean definitions
`costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes`, `NLoc`, `NSet`
(`UnionPsi.lean`) and `corrProd`, `corrRestr` (`UnionGrojnowski.lean`). On 12 December 2026
the product statements in the three arXiv PDFs were compared with Theorem A.2 and the last
step of the proof of Proposition A.5 in the note. -/
def costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes : Prop :=
  ∀ d e : PowType, corrProd (NLoc d) (NLoc e) =
    fun κ => ((d + e).prod fun k _ => ((d k + e k).choose (d k) : RatFunc ℚ)) * NLoc (d + e) κ

/-- **Statement F** in the form of Corollary A.3 of `union_correspondence_note.tex`:
`Ψ(f g) = Ψ(f) ⋆ Ψ(g)` for symmetric functions `f, g`, and `Ψ(1) = [H_0]`. -/
def StatementFPsi : Prop :=
  (∀ f g : SymFun (RatFunc ℚ), psiMap (f * g) = corrProd (psiMap f) (psiMap g)) ∧
    psiMap 1 = unitClass

/-- **Nakajima's Jack fixed-point theorem through the note's dictionary**
(`union_correspondence_note.tex`, Theorem A.6): `Ψ((-1)^{|λ|} ς(J_λ)) = [I_λ]` at `ε₁ = α`,
`ε₂ = -1`, for every Jack family `P` and every partition `λ`. Lean does not prove this statement. It
is a hypothesis of `statementF_of_GrojnowskiProduct` and `unionJack_of_GrojnowskiProduct`. The
library proves `unionJack` and `statementF` without it.

**Published result.** H. Nakajima, *More lectures on Hilbert schemes of points on surfaces*, Adv.
Stud. Pure Math. 69 (2016), 173–205, [arXiv:1401.6782v1](https://arxiv.org/abs/1401.6782v1),
Theorem 3.18 (p. 21) and Corollary 3.20 with the display after it (p. 22), after Li, Qin and Wang,
arXiv:math/0411255.

In the arXiv version, Nakajima uses `X = ℂ²` with coordinates `(z, ξ)` and the action
`(t_1, t_2)·(z, ξ) = (t_1 z, t_2 ξ)` (p. 8), the fixed point
`I_λ = (ξ^{λ_1}, z ξ^{λ_2}, …)` ((2.10), p. 10), and the Jack functions of Macdonald VI.10 with the
parameter `α` renamed `k` (p. 14). As printed: under the isomorphism (3.14) together with (3.15)
(p. 20), `Λ ⊗ ℚ(ε₁, ε₂) ≅ H^{T,lf}_*(L^*C)_loc`, which sends `p_λ` to `P_{−λ_1}(β) P_{−λ_2}(β) ⋯ 1`
((2.20), p. 13), the class `(1/e(T^{≤0}_{I_λ})) [I_λ]` "corresponds to the Jack symmetric
function" `P^{(k)}_λ` with `k = −ε₂/ε₁` (Theorem 3.18). Corollary 3.20 gives
`e(T^{≤0}_{I_λ}) = ∏_{s∈λ} ((l(s)+1)ε₁ − a(s)ε₂)`, and the display after it, by Macdonald VI
(10.21), gives `[I_λ] = ε₁^{|λ|} J^{(k)}_λ`, with `J^{(k)}_λ` the integral form of Macdonald VI
(10.22).

**The step in the note.** The identification of Nakajima's isomorphism with the map `Ψ` of this
library composed with the twist `ς`. It is union note Theorem A.6 with its Proposition A.5, which
identifies Nakajima's creation operator `𝔭_{−n}(a)` with `a ⋆ [𝔑_{(n)}]`, and Theorem A.2
(`costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes`). Nakajima's isomorphism
is defined through equivariant Borel–Moore homology and Nakajima's creation operators, which
Mathlib lacks. So Nakajima's theorem cannot be stated in Lean as printed without this
identification, and the statement covers both parts.

**Differences between Nakajima's statement and the Lean statement.**
* Coordinates: Nakajima's `(z, ξ)` is the note's `(y, x)`, so Nakajima's `(ε₁, ε₂)` is the note's
  `(ε₂, ε₁)` (note, after Theorem A.6). Nakajima's `k = −ε₂/ε₁` is then the note's
  `α = −ε₁/ε₂`, which is `jackAlpha` at `ε₁ = α`, `ε₂ = -1`.
* Normalization: Nakajima's `ε₁^{|λ|} J^{(k)}_λ` is the note's `ε₂^{|λ|} J_λ`, which is
  `(-1)^{|λ|} J_λ` at `ε₂ = -1`.
* Nakajima uses the axis `ξ = 0`, whose equivariant class is his `ε₂`
  ([p. 18](https://arxiv.org/pdf/1401.6782v1#page=18)). After the coordinate swap this is
  the note's `ε₁`. Each creation operator therefore contributes one factor of `α` at our
  specialization. With Proposition A.5 this gives `p_λ ↦ Ψ(ς(p_λ))`, where `ς(p_k) = α p_k`
  (`sigmaA`).
* The Lean statement quantifies over every family `P` with `IsJackP jackAlpha P`, and `jackJ` is
  the integral form built from `P`. Nakajima's statement concerns the Jack function itself.
* The Lean statement lives in the localized model: `psiMap` and `fixedClass` are restrictions to
  the fixed points, `fixedClass λ` being `e_λ` at `I_λ` and `0` elsewhere.
The note's second referee pass checked the theorem in this form for all partitions of size at most
`4` (note, after Theorem A.6).

**Check.** Checked on 9 December 2026 by reading the TeX source
`lecture.tex` of arXiv:1401.6782v1, lines 700–702, 871–874,
1087–1089, 1150–1186, 1685–1708 and 1744–1831, against the arXiv v1 PDF,
pp. 8, 10, 13,
14, 20, 21 and 22, and `union_correspondence_note.tex` lines 2838–2870. On 12 December 2026
the axis class on p. 18 and the monic and integral normalizations on pp. 20–22 were compared
with `sigmaA` and `psiMap`. -/
def nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ lam : YoungDiagram,
      psiMap (((-1 : RatFunc ℚ) ^ lam.size) • sigmaA (jackJ jackAlpha P lam)) = fixedClass lam

end

end UnionCorr
