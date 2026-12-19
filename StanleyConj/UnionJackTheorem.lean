import StanleyConj.UnionPsiProofs

/-!
# The Jack equality `g_T = (-1)^N [TC_T]` for every triple

`union_correspondence_note.tex`, Corollary 2.3 and equation (2.1), with Appendix A (version of
7 December 2026). The Jack equality uses two admissions. Theorem A.2 of the note proves a
binomial formula for the product of stratum closures. Theorem A.6 uses Nakajima's fixed-point
identity and the note's identification of his map with `Ψ ∘ ς`. Both admissions include the
passage to localized chart restrictions. The remaining hypothesis `TangentSpaceNonzero` is
proved as `tangentSpaceNonzero` in `TangentSpaceProof.lean`.

Notation. `Ψ` is the map `psiMap` of `UnionPsi.lean`, `⋆` is the product `corrProd` of
`UnionGrojnowski.lean`, `𝔑_μ` is the closure of the set of subschemes that are disjoint unions of
punctual subschemes of lengths `μ_1, μ_2, …` (`NSet`, `NLoc` in `UnionPsi.lean`), `m_j(μ)` is the
number of parts of `μ` equal to `j`, and `ς` is the twist `ς(p_k) = α p_k` (`sigmaA`).

* `costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds`
  (Theorem A.2 of the note):
  `[𝔑_μ] ⋆ [𝔑_ν] = ∏_j binom(m_j(μ) + m_j(ν), m_j(μ)) [𝔑_{μ∪ν}]`. Costello and Grojnowski
  (arXiv:math/0310189v1, Theorems 6.1.1–6.1.2) describe the Fock space product. Mozgovoy
  (arXiv:2612.06115v1, proof of Theorem 1.4) uses its equivariant form on Nakajima monomials.
  The formula for stratum closures and its dimension-count proof are the note's.
* `nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi_holds` (Theorem A.6):
  `Ψ((-1)^{|λ|} ς(J_λ)) = [I_λ]` at `ε₁ = α`, `ε₂ = -1`. The fixed-point statement is Nakajima,
  "More lectures on Hilbert schemes of points on surfaces" (arXiv:1401.6782), Thm. 3.18 and
  Cor. 3.20, after Li, Qin and Wang (published). The note identifies Nakajima's isomorphism
  with `Ψ ∘ ς` using its Proposition A.5 on the creation operators.
* `TangentSpaceNonzero` (`[V_T] ≠ 0` at `ε₁ = α`, `ε₂ = -1`): a hypothesis here. It is proved as
  `tangentSpaceNonzero` in `TangentSpaceProof.lean` (which imports this file through the files of
  `window_germ_algebraic.tex`), from the tangent cone of the chart (`WGA.initialChart`) and its
  weights.

From these, and the Jack norm formula `SymFun.jackForm_jackJ_self` (proved, `JackLimitMain.lean`):
* `statementFPsi`: Corollary A.3, Statement F in the form `Ψ(f g) = Ψ(f) ⋆ Ψ(g)`.
* `statementF`: Statement F in the localized form of `UnionGrojnowski.lean`.
* `unionJack_of`: Conjecture 1 of `UnionConjectures.lean` given `TangentSpaceNonzero`; the
  unconditional `unionJack` is in `TangentSpaceProof.lean`. For every triple `T = (μ, ν; λ)`,
  `g_T = (-1)^N [TC_T]` at `ε₁ = α`, `ε₂ = -1`, stated in the chart space.

Everything is in the localized model: the restriction of a class to a fixed point is the class of
its tangent cone (union note (C4); D. Anderson and W. Fulton, *Equivariant Cohomology in Algebraic
Geometry*, Cambridge Stud. Adv. Math. 210, 2024, §17.4, Proposition 4.1, with the check recorded
in `UnionGrojnowski.lean`), and `⋆` is given by the localization formula.
-/

open MvPolynomial SymFun

namespace UnionCorr

noncomputable section

/-! ## Results left as `sorry` -/

/-- **Product of the classes of stratum closures `[𝔑_μ]`** (left as `sorry`).

**Published:** Costello and Grojnowski, [arXiv:math/0310189v1, §6.1](https://arxiv.org/pdf/math/0310189v1#page=17),
define the union correspondence on p. 17 and state the Hopf algebra and Fock space
identifications for smooth connected projective surfaces in Theorems 6.1.1 and 6.1.2 on p. 18.
Mozgovoy, [arXiv:2612.06115v1, proof of Theorem 1.4, p. 8](https://arxiv.org/pdf/2612.06115v1#page=8),
uses `p_μ ⋆ p_ν = p_{μ∪ν}` for Nakajima monomials equivariantly on smooth quasi-projective
surfaces, citing Grojnowski §3. These passages give no proof of the product identity.

**Ours:** Theorem A.2 (`thm:F`, line 2642) of `union_correspondence_note.tex` (7 December 2026)
proves `[𝔑_μ] ⋆ [𝔑_ν] = ∏_j binom(m_j(μ) + m_j(ν), m_j(μ)) [𝔑_{μ∪ν}]` in integral equivariant
cohomology by a dimension count in equivariant Chow groups using Briançon's theorem.
The admission includes this stratum formula and its expression at fixed points via `NLoc`,
(C4) and the localization formula for `corrProd`. The cohomological statement (C4) is Anderson
and Fulton, §17.4, Proposition 4.1.

**What Grojnowski prints.** I. Grojnowski, *Instantons and affine algebras I: the Hilbert scheme
and vertex operators*, Math. Res. Lett. 3 (1996), 275–291. Page numbers are those of the journal,
read in the journal version (PDF page =
printed page − 274). The text of arXiv:alg-geom/9506020v1 (25 June 1995) has the same statements
with the same numbers (Theorem 2 is on its p. 7, Proposition 6 and Theorem 7 on its p. 9). The
paper says of itself "which is only an announcement" (p. 275). Setting (§3, pp. 281–282): `X` a
smooth algebraic surface, `S^n X̃` its Hilbert scheme of `n` points, `π` the map
to `S^n X`. For a partition `α = (1^{α_1} 2^{α_2} ⋯)` of `n` the stratum `S^n_α X̃ = π^{-1}(S^n_α X)`
consists of the subschemes `⊕ A_{i,r}` (`1 ≤ r ≤ α_i`) with `A_{i,r}` of length `i` supported at
one point `γ_{i,r}`, the points `γ_{i,r}` distinct. `Λ_{ab}` is the closure in
`S^a X̃ × S^{a+b} X̃ × S^b X̃` of the triples `(A_1, A_2, A_3)` with `A_2` in the open stratum and an
exact sequence `0 → A_1 → A_2 → A_3 → 0`. For a cohomology theory `H` as in §2,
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
  arXiv:math/0310189v1, §6.1 (pp. 17–18), for a smooth connected projective surface `X`. `E_{n,m}` is the
  closure of the triples `(a, b, c)` of subschemes with `a ∩ b = ∅` and `a ∪ b = c`, and
  `m`, `c` are the product and coproduct that it defines on `F = ⊕ H^i(Hilb^n X, ℂ)`. Theorem
  6.1.1 (Grojnowski [10]): "`m` and `c` give `F` the structure of a commutative, cocommutative
  graded Hopf algebra". Theorem 6.1.2 (Grojnowski [10], Nakajima [19]): the map `[Z_n]` induces an
  isomorphism `H^*(X, ℂ) ≅ Prim_n(F)` and "a canonical isomorphism of graded Hopf algebras
  `F ≅ F(H^*(X, ℂ)) = Sym^*(H^*(X, ℂ) ⊗ x ℂ[x])`", so that the product `m` is the product of
  the symmetric algebra. For a smooth surface that is not projective they say that the isomorphism
  is one of coalgebras, and of algebras for compactly supported cohomology. No proof is printed.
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

**Translation to `costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes`.**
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
theorem costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds :
    costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes := by
  sorry

/-- **Nakajima's Jack fixed-point theorem, through our dictionary** (left as `sorry`):
`Ψ((-1)^{|λ|} ς(J_λ)) = [I_λ]` at `ε₁ = α`, `ε₂ = -1`.

**Published:** H. Nakajima, *More lectures on Hilbert schemes of points on surfaces*, Adv. Stud.
Pure Math. 69 (2016), 173–205, [arXiv:1401.6782v1](https://arxiv.org/abs/1401.6782v1),
Theorem 3.18 (p. 21) and Corollary 3.20 with the display after it (p. 22), after Li, Qin and Wang, arXiv:math/0411255.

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

**Ours:** the identification of Nakajima's isomorphism with the map `Ψ` of this library composed
with the twist `ς`. It is union note Theorem A.6 with its Proposition A.5, which identifies
Nakajima's creation operator `𝔭_{−n}(a)` with `a ⋆ [𝔑_{(n)}]`, and Theorem A.2
(`costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds`). Nakajima's
isomorphism is defined through equivariant Borel–Moore homology and Nakajima's creation operators,
which Mathlib lacks. So Nakajima's theorem cannot be stated in Lean as printed without this
identification, and the one `sorry` covers both parts.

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
theorem nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi_holds : nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi := by
  sorry

/-! ## Consequences -/

/-- **Statement F** (`union_correspondence_note.tex`, Corollary A.3): `Ψ(f g) = Ψ(f) ⋆ Ψ(g)` and
`Ψ(1) = [H_0]`. From
`costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds`. -/
theorem statementFPsi : StatementFPsi :=
  statementFPsi_of_GrojnowskiProduct
    costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds

/-- **Statement F** in the localized form of `UnionGrojnowski.lean`: for every Jack family and all
finitely supported `ϑ₁`, `ϑ₂`, `toSym (ϑ₁ ⋆ ϑ₂) = toSym ϑ₁ · toSym ϑ₂`. From
`costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds` and
`nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi_holds`. -/
theorem statementF : StatementF :=
  statementF_of_GrojnowskiProduct
    costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds
    nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi_holds

/-- **The Jack equality** (`union_correspondence_note.tex`, Corollary 2.3 and equation (2.1)),
given `[V_T] ≠ 0`: for
every triple `T = (μ, ν; λ)`, `g_T = (-1)^N [TC_T]` at `ε₁ = α`, `ε₂ = -1`. The unconditional
`unionJack` is in `TangentSpaceProof.lean`, which proves `TangentSpaceNonzero`. -/
theorem unionJack_of (hT : TangentSpaceNonzero) : UnionJack :=
  unionJack_of_GrojnowskiProduct
    costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds
    nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi_holds hT

end

end UnionCorr
