import StanleyConj.UnionGrojnowskiProofs

/-!
# Statement F through the classes `[𝔑_κ]`: the algebra of Appendix A

This file defines the map `Ψ` from symmetric functions to classes on the Hilbert schemes of
points of the plane, by `Ψ(p_d) = ∏_k d_k! · [𝔑_d]`, and states the two inputs of the proof of
Statement F (`StatementFPsi`) and of the Jack equality `unionJack`: Grojnowski's product
(`costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes`) and Nakajima's theorem
on the Jack fixed-point classes. The proofs from
these inputs are in `UnionPsiProofs.lean`, and the inputs are left as `sorry` in
`UnionJackTheorem.lean`. Everything is in the localized model of `UnionGrojnowski.lean`, at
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
  system*, arXiv:math/0310189v1, Theorems 6.1.1 and 6.1.2 (pp. 17–18), for `⋆` as the product of
  the symmetric algebra.
* S. Mozgovoy, *Refined b-conjecture, Hurwitz theory and Hilbert schemes*, arXiv:2612.06115v1,
  proof of Theorem 1.4, for the torus-equivariant form of the same statement.

**The classes `[𝔑_κ]`.** For a partition `κ`, here in multiplicity form `d : PowType` (`d k` parts
equal to `k`), `𝔑°_d` is the set of the subschemes `ξ_1 ⊔ … ⊔ ξ_ℓ`, with `ξ_i` of length `κ_i`
supported at one point, these points being pairwise different, and `𝔑_d` is its closure.
* In the chart `U_λ`, `𝔑°_d` is the set of the chart points whose ideal is the intersection of
  ideals `J_i` of colengths `κ_i` with radicals the maximal ideals of pairwise different points
  (`NSet`).
* The restriction of `[𝔑_d]` to `I_λ` is, by property (C4) of the note (§1: the restriction of
  a class to a fixed point is the class of the tangent cone there), the class of the tangent
  cone of the closure of `NSet d λ` in the chart, divided by the class of the tangent space of
  the chart (`NLoc`, built from `localClass`).

**The statements.**
* `costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes` (Theorem A.2):
  `[𝔑_d] ⋆ [𝔑_e] = ∏_k binom(d_k + e_k, d_k) · [𝔑_{d+e}]`. The statement is published without
  proof (see the sources above). The note proves it by a count of dimensions in equivariant Chow
  groups. That proof needs intersection theory, which Mathlib lacks. It is left as `sorry`
  (`costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds`,
  `UnionJackTheorem.lean`), and so is
  `nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi_holds`.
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
  the chart of `H_0`, which has no coordinates), and `statementFPsi_of_GrojnowskiProduct`. These use no
  `sorry`.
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

/-- **Grojnowski's product**, in the form of Theorem A.2 of `union_correspondence_note.tex`:
`[𝔑_d] ⋆ [𝔑_e] = ∏_k binom(d_k + e_k, d_k) · [𝔑_{d+e}]`. It states that `⋆` is the product of
the symmetric algebra under Nakajima's Fock space identification, credited to Grojnowski (Math.
Res. Lett. 3 (1996), §3, whose Theorem 2 is the Hopf algebra structure) and published without
proof: Costello–Grojnowski, arXiv:math/0310189v1, Theorems 6.1.1 and 6.1.2, and, torus-
equivariantly, Mozgovoy, arXiv:2612.06115v1, proof of Theorem 1.4. The form in the classes `[𝔑_d]`
and its proof (a count of dimensions in equivariant Chow groups) are the note's. See the docstring
of `costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds` in
`UnionJackTheorem.lean`. It is not proved here. -/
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
`ε₂ = -1`, for every Jack family `P` and every partition `λ`. Published, for Nakajima's
isomorphism: Nakajima, arXiv:1401.6782v1, Theorem 3.18 (p. 21) and Corollary 3.20 with the display
after it (p. 22). Ours: the identification of Nakajima's isomorphism with `Ψ ∘ ς`, through
Proposition A.5 of `union_correspondence_note.tex`. The differences of conventions are listed at
`nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi_holds` (`UnionJackTheorem.lean`). -/
def nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ lam : YoungDiagram,
      psiMap (((-1 : RatFunc ℚ) ^ lam.size) • sigmaA (jackJ jackAlpha P lam)) = fixedClass lam

end

end UnionCorr
