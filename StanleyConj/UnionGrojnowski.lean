import StanleyConj.UnionConjectures

/-!
# Grojnowski's union correspondence: Statement F and Lemma 2.2

This file defines Grojnowski's union correspondence `𝔏_{r,s}` in the charts of the Hilbert
schemes (Definition 2.1 of the note below), proves its basic properties (Lemma 2.2), and states
Statement F, that the product induced by `𝔏` is the product of symmetric functions, and the algebra
structure announced by Grojnowski without proof.

**Sources.**
* `union_correspondence_note.tex` (`stanley/hidden_structure_2/`, version of 7 December 2026), ours
  and unpublished, §2 and Appendix C, called the note.
* I. Grojnowski [Gro96], *Instantons and affine algebras I: the Hilbert scheme and vertex
  operators*, Math. Res. Lett. 3 (1996), 275–291, Theorem 2 (pp. 282–283) and Theorem 7 (p. 285).
* K. Costello, I. Grojnowski [CG03], *Hilbert schemes, Hecke algebras and the Calogero–Sutherland
  system*, arXiv:math/0310189v1, Theorem 6.1.1 (Grojnowski's theorem, without proof).
* A. Okounkov, R. Pandharipande [OP10], *Quantum cohomology of the Hilbert scheme of points in the
  plane*, Invent. Math. 179 (2010), 523–557, §2.4, as stated in R. Mickler [Con], arXiv:2606.17822v3,
  §4.4 (not opened).
* H. Nakajima, *Lectures on Hilbert schemes of points on surfaces*, University Lecture Series 18,
  American Mathematical Society (1999), Proposition 5.8, p. 67.

Notation. `H_k` is the Hilbert scheme of `k` points of `ℂ²`, and `𝕋 = (ℂ^×)²` acts on it through
the scalings of `x` and `y`, with characters `ε₁`, `ε₂`. For a triple `T = (μ, ν; λ)`, `V_T` is the
tangent space at `I_T` of the chart of `H_{|μ|} × H_{|ν|} × H_{|λ|}` (`UnionChart.lean`), and
`TC_T` is the tangent cone of `𝔏` at `I_T`.

**Statement F without equivariant cohomology.** Mathlib has no equivariant cohomology of the
Hilbert schemes. The statement is made in localized form.
* The fixed points of `𝕋` on `H_k` are isolated, the monomial ideals `I_λ`. By the localization
  theorem a class in `H^*_𝕋(H_k) ⊗ ℚ(ε₁, ε₂)` is determined by its restrictions to the `I_λ`, a
  function on the partitions of `k`.
* Everything is evaluated at `ε₁ = α`, `ε₂ = -1`, where the tangent weights at `I_λ` are the
  upper hooks `hU_b` and the negatives `-hL_b` of the lower hooks (union note §1). A class is a
  function `ϑ` from partitions to `ℚ(α)`. The Euler class of `T_{I_λ} H_k` is
  `e_λ = ∏_b hU_b · (-hL_b)` (`eulerJ`), and the class of the point `I_λ` has the restriction
  `e_λ` at `I_λ` and `0` elsewhere.
* The restriction of `[𝔏_{|μ|,|ν|}]` to `I_T = (I_μ, I_ν, I_λ)` is the class of the tangent cone
  `TC_T` in `V_T` (union note (C4)). This is D. Anderson and W. Fulton, *Equivariant Cohomology
  in Algebraic Geometry*, Cambridge Stud. Adv. Math. 210, Cambridge University Press, 2024,
  §17.4, Proposition 4.1, which they prove by the deformation to the normal cone. The proposition
  takes a `𝕋`-stable closed subvariety of a variety and a fixed point at which the variety is
  nonsingular and its tangent weights are nonzero. Here the variety is the smooth
  `H_{|μ|} × H_{|ν|} × H_{|λ|}`, and its tangent weights at `I_T` are nonzero. The proposition was
  read on 18 December 2026 in the authors' draft of 31 August 2021 (p. 339). In the printed book
  §17.4 begins on p. 320; the printed label of the proposition was not checked. Lean defines the
  restriction by this property: `[TC_T]` in the chart space divided by `[V_T]` (`corrRestr`).
* By the localization formula, `ϑ₁ ⋆ ϑ₂ = p_{3*}([𝔏] · p_1^* ϑ₁ · p_2^* ϑ₂)` has the restriction
  `Σ_{μ,ν} [𝔏]|_{(μ,ν,λ)} ϑ₁(μ) ϑ₂(ν) / (e_μ e_ν)` at `I_λ` (`corrProd`).
* The Nakajima–Grojnowski identification sends the class of `I_λ` to `J_λ` with `α = -ε₁/ε₂`
  (OP10 §2.4, as stated in Con §4.4; not opened), so a class with restrictions `ϑ` goes to
  `Σ_λ ϑ(λ)/e_λ · J_λ` (`toSym`). A normalization `[I_λ] ↦ c^{|λ|} J_λ` gives the same statement,
  since `|λ| = |μ| + |ν|` on `𝔏`.

**Statements.**
* `StatementF`: `toSym (ϑ₁ ⋆ ϑ₂) = toSym ϑ₁ · toSym ϑ₂` for all finitely supported `ϑ₁`, `ϑ₂`.
  `StatementFBasis` is the same for the classes of the fixed points:
  `J_μ J_ν = Σ_λ [𝔏]|_{(μ,ν,λ)} / e_λ · J_λ`. Both have the restriction (C4) built in.
* `FImpliesUnionJack`, `UnionJackImpliesF`: given `TangentSpaceNonzero` (`[V_T] ≠ 0` at
  `ε₁ = α`, `ε₂ = -1`), Statement F and Conjecture 1 (`UnionJack`) are equivalent. Proved in
  `UnionGrojnowskiProofs.lean`, together with `StatementFIffBasis`, from the Jack norm formula
  `⟨J_λ, J_λ⟩_α = ∏_b hU_b hL_b` (`SymFun.jackForm_jackJ_self`, Macdonald VI (10.16), (10.21),
  (10.22), proved in `JackLimitMain.lean`).
* `grojnowski1996_thm_2_product_comm_assoc_unit` (Gro96 Theorem 2, the product part): `⋆` is commutative, associative, with
  unit the class of the point `H_0`. It follows from Statement F.
* `UnionContainment` (Lemma 2.2 (iii)): every point `(I_1, I_2, I)` of `𝔏` satisfies
  `I_1 I_2 ⊆ I ⊆ I_1 ∩ I_2`, stated in the charts.
* `UnionIrreducible` (Lemma 2.2 (i)): `𝔏_{r,s}` is irreducible of dimension `2(r+s)`, stated in
  the charts. A nonempty open subset of an irreducible variety is irreducible of the same
  dimension, so in a chart that meets `𝔏` the ideal of `𝔏` is prime of dimension `2(r+s)`.

Not stated: Lemma 2.2 (ii) (`𝔏` is Lagrangian), which needs the symplectic forms of the charts;
Lemma 2.2 (iv) (properness over `H_{r+s}`), which is not a statement about one chart; the
coproduct of Gro96 Theorem 2 and the Fock space of Theorem 7. The `K`-theoretic form of
Statement F (union note Appendix C) and its equivalence with Claim K (`UnionMac`) are in
`UnionFK.lean` and `UnionFKProofs.lean`.
-/

open MvPolynomial SymFun

namespace UnionCorr

noncomputable section

/-! ## The localized model -/

/-- `e_λ = ∏_{b∈λ} hU_b · (-hL_b)`: the Euler class of `T_{I_λ} H_{|λ|}` at `ε₁ = α`, `ε₂ = -1`. -/
def eulerJ (lam : YoungDiagram) : RatFunc ℚ :=
  ∏ c ∈ lam.cells, jackUpper jackAlpha lam c * -jackLower jackAlpha lam c

/-- `[𝔏_{|μ|,|ν|}]|_{I_T}` at `ε₁ = α`, `ε₂ = -1`, by (C4) the class of the tangent cone `TC_T` in
`V_T`: `[TC_T]` in the chart space divided by `[V_T]`. It is `0` unless `|λ| = |μ| + |ν|`. -/
def corrRestr (μ ν lam : YoungDiagram) : RatFunc ℚ :=
  if lam.size = μ.size + ν.size then evalJack (classTC μ ν lam) / evalJack (classTS μ ν lam)
  else 0

/-- `ϑ₁ ⋆ ϑ₂ = p_{3*}([𝔏] · p_1^* ϑ₁ · p_2^* ϑ₂)` by the localization formula: its restriction to
`I_λ` is `Σ_{μ,ν} [𝔏]|_{(μ,ν,λ)} ϑ₁(μ) ϑ₂(ν) / (e_μ e_ν)`. -/
def corrProd (ϑ₁ ϑ₂ : YoungDiagram → RatFunc ℚ) (lam : YoungDiagram) : RatFunc ℚ :=
  ∑ᶠ (μ : YoungDiagram) (ν : YoungDiagram), corrRestr μ ν lam * ϑ₁ μ * ϑ₂ ν / (eulerJ μ * eulerJ ν)

open Classical in
/-- The class of the point `I_λ`: the restriction `e_λ` at `I_λ` and `0` elsewhere. -/
def fixedClass (lam : YoungDiagram) : YoungDiagram → RatFunc ℚ :=
  Pi.single lam (eulerJ lam)

/-- The Nakajima–Grojnowski identification at `ε₁ = α`, `ε₂ = -1`: the class with restrictions `ϑ`
is `Σ_λ ϑ(λ)/e_λ [I_λ]`, and `[I_λ] ↦ J_λ`. -/
def toSym (P : YoungDiagram → SymFun (RatFunc ℚ)) (ϑ : YoungDiagram → RatFunc ℚ) :
    SymFun (RatFunc ℚ) :=
  ∑ᶠ lam, (ϑ lam / eulerJ lam) • jackJ jackAlpha P lam

/-! ## Statement F -/

/-- **Statement F** (Grojnowski; union note §2), localized at the fixed points and evaluated at
`ε₁ = α`, `ε₂ = -1`, with the restrictions of `[𝔏]` given by (C4): the product `⋆` induced by the
class of the union correspondence is the product of symmetric functions. -/
def StatementF : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ ϑ₁ ϑ₂ : YoungDiagram → RatFunc ℚ, (Function.support ϑ₁).Finite →
      (Function.support ϑ₂).Finite →
        toSym P (corrProd ϑ₁ ϑ₂) = toSym P ϑ₁ * toSym P ϑ₂

/-- **Statement F on the classes of the fixed points**:
`J_μ J_ν = Σ_λ [𝔏]|_{(μ,ν,λ)} / e_λ · J_λ`. Equivalent to `StatementF` by bilinearity. -/
def StatementFBasis : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ μ ν : YoungDiagram,
      jackJ jackAlpha P μ * jackJ jackAlpha P ν =
        ∑ᶠ lam, (corrRestr μ ν lam / eulerJ lam) • jackJ jackAlpha P lam

/-- Statement F and its form on the classes of the fixed points are equivalent. -/
def StatementFIffBasis : Prop := StatementF ↔ StatementFBasis

/-- `[V_T] ≠ 0` at `ε₁ = α`, `ε₂ = -1`, for every triple. Both links with Conjecture 1 need it,
because `corrRestr` divides by it. It follows from the smoothness of Haiman's chart `U_λ` at
`I_λ`, with the tangent weights of union note (1.1) (Nakajima, Prop. 5.8): the tangent cone of
the chart is then the linear space `V_T`, whose class in the chart space is the product of the
weights of the quotient, none of which is `0` at `ε₁ = α`, `ε₂ = -1`. Proved as
`tangentSpaceNonzero` in `TangentSpaceProof.lean`. -/
def TangentSpaceNonzero : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → evalJack (classTS μ ν lam) ≠ 0

/-- Statement F implies Conjecture 1 (union note, Corollary 2.3 with (C4)), given
`TangentSpaceNonzero`. The proof uses the Jack norm formula `SymFun.jackForm_jackJ_self`. -/
def FImpliesUnionJack : Prop := TangentSpaceNonzero → StatementF → UnionJack

/-- Conjecture 1 implies Statement F, given `TangentSpaceNonzero`. The proof uses the Jack norm
formula and the expansion in the basis `J_λ`. -/
def UnionJackImpliesF : Prop := TangentSpaceNonzero → UnionJack → StatementF

/-! ## Grojnowski's algebra -/

/-- The class of the point `H_0 = {ℂ[x, y]}`, the unit. -/
def unitClass : YoungDiagram → RatFunc ℚ := fixedClass ⊥

/-- **Grojnowski, Gro96 Theorem 2, pp. 282–283** (the product part): `⋆` is commutative and
associative, with unit the class of the point `H_0`. Gro96 states it in a Hopf algebra and remarks
that, except for the comultiplication being an algebra homomorphism, it comes with the formalism.
CG03 Theorem 6.1.1 states it again. The Lean statement is the localized form at `ε₁ = α`,
`ε₂ = -1` for finitely supported classes, and the comultiplication is not stated. It follows from
`StatementF`. -/
def grojnowski1996_thm_2_product_comm_assoc_unit : Prop :=
  (∀ ϑ₁ ϑ₂ : YoungDiagram → RatFunc ℚ, (Function.support ϑ₁).Finite →
      (Function.support ϑ₂).Finite → corrProd ϑ₁ ϑ₂ = corrProd ϑ₂ ϑ₁) ∧
    (∀ ϑ₁ ϑ₂ ϑ₃ : YoungDiagram → RatFunc ℚ, (Function.support ϑ₁).Finite →
      (Function.support ϑ₂).Finite → (Function.support ϑ₃).Finite →
        corrProd (corrProd ϑ₁ ϑ₂) ϑ₃ = corrProd ϑ₁ (corrProd ϑ₂ ϑ₃)) ∧
    (∀ ϑ : YoungDiagram → RatFunc ℚ, (Function.support ϑ).Finite → corrProd unitClass ϑ = ϑ)

/-! ## Lemma 2.2 in the charts -/

/-- **Union note, Lemma 2.2 (iii).** Every point `(I_1, I_2, I)` of `𝔏` satisfies
`I_1 I_2 ⊆ I ⊆ I_1 ∩ I_2`. In the chart at `I_T`: every point of the zero set of the ideal of `𝔏`
is a point of the three charts with these inclusions. -/
def UnionContainment : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
    ∀ z ∈ zeroLocus ℂ (unionIdeal μ ν lam),
      IsChartPoint μ (comp1 z) ∧ IsChartPoint ν (comp2 z) ∧ IsChartPoint lam (comp3 z) ∧
        pointIdeal μ (comp1 z) * pointIdeal ν (comp2 z) ≤ pointIdeal lam (comp3 z) ∧
        pointIdeal lam (comp3 z) ≤ pointIdeal μ (comp1 z) ⊓ pointIdeal ν (comp2 z)

/-- **Union note, Lemma 2.2 (i).** `𝔏_{r,s}` is irreducible of dimension `2(r+s)`. In a chart that
meets `𝔏`, its ideal is prime and its zero set has dimension `2(r+s)`. -/
def UnionIrreducible : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → (unionSet μ ν lam).Nonempty →
    (unionIdeal μ ν lam).IsPrime ∧
      Geo.krullDim (unionIdeal μ ν lam) = ((2 * (μ.size + ν.size) : ℕ) : WithBot ℕ∞)

end

end UnionCorr
