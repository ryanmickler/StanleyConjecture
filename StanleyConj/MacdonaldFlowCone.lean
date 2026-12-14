import StanleyConj.MacdonaldFlowResolution
import StanleyConj.MacdonaldFlowWeights
import StanleyConj.SchurLittlewoodRichardson
import StanleyConj.Homogeneity
import StanleyConj.UnionMacWalls

/-!
# The flow model for the K-polynomial of the union tangent cone

The ambient comparison is (4) and (6) of
`879bab1:notes/macdonald_flow_tangent_cone.md`, §§1–4. The conjectural
resolution extends the one-vertex construction of
`879bab1:notes/macdonald_flow_resolution.md`, §§1–6. We group by direct
edges and margins because the general block coefficients are rational.
The groups are singletons for one intermediate vertex.

The first existence statement, `MacdonaldFlow.Cone.AmbientSpaceTheorem`,
is proved in `MacdonaldFlowAmbient`. The second,
`MacdonaldFlow.Cone.FlowResolutionConjecture`, asks for one exact complex
with prescribed groups of generators. Summing their Euler characters
gives the ambient identity. The proof of the ambient identity instead
uses the degree-one generators of the actual cone and the lattice formula.
It places no labels on a resolution.
-/

noncomputable section

open MvPolynomial Geo UnionCorr UnionCorr.Windowing SymFun Finset

namespace MacdonaldFlow

/-- Schur support of the triple (μ,ν;λ) means that the ordinary
Littlewood–Richardson coefficient of s_λ in s_μ s_ν is positive.
This allows multiplicities greater than one. It implies matching sizes
and containment of both inputs in λ. Nonempty inputs are separate
hypotheses. The flow polytope and the pairing formula are also defined
outside this support. -/
def Supported (μ ν lam : YoungDiagram) : Prop := 0 < lrCoeff μ ν lam

variable {μ ν lam : YoungDiagram}

/-- A supported triple has matching sizes in the input-first convention. -/
theorem Supported.size (h : Supported μ ν lam) : μ.size + ν.size = lam.size :=
  lrCoeff_ne_zero_size (ne_of_gt h)

/-- Schur support is equivalent to positive tableau count. We use
`SchurFacts.lrCoeff_eq_card_tableaux`, Stanley, *Enumerative Combinatorics*,
vol. 2 (1999), Theorem A1.3.3, p. 432, with shape λ/μ and content ν. -/
theorem supported_iff_tableau_count (μ ν lam : YoungDiagram) :
    Supported μ ν lam ↔ 0 < Nat.card (SchurFacts.LRTableaux μ ν lam) := by
  rw [Supported, SchurFacts.lrCoeff_eq_card_tableaux]
  norm_cast

/-- The summand W_μ(f) Z^r X^c in (2) of
`879bab1:notes/macdonald_flow_tangent_cone.md`, §1. The signed edge
and block coefficient depends on the full forward flow. The node monomial
depends only on the sink and source margins (r,c). The endpoint factor
Eₛ is common to the sum and is omitted here. -/
def physicalSummand (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram)
    (f : TripleForward μ ν lam → ℤ) : QQt :=
  signedWeight P μ f * kernel (Xnode ν lam) (Znode ν lam) (margins f)

/-- The numerator 𝒩ₛ(T) for T = (μ,ν;λ) and s = μ′₂, evaluated at the
physical nodes. Sum `physicalSummand` over the projected integer points
once each. Neither the common prefactor Eₛ nor the number of return
tables enters the summand. Multiplying by Eₛ gives `endpointSum`.

`MacdonaldFlow.clearedNumerator_eq_shiftNumerator` compares the two
finite calculations before multiplication, even when Eₛ vanishes.
`MacdonaldFlow.Cone.ambientSpaceTheorem_holds` identifies the same
numerator with a monomial times a K-polynomial on Schur support. -/
def clearedNumerator (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : QQt :=
  latticeSum (physicalSummand P μ ν lam)

/-- The hook ratio and endpoint correction multiply the entire numerator once. -/
theorem endpointSum_eq_prefactor_mul (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) :
    endpointSum P μ ν lam = prefactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam :=
  rfl

/-- The monomial m_μ = q^a t^(k(k+1)/2) of (4) in
`879bab1:notes/macdonald_flow_tangent_cone.md`, §1. Here k = |μ|
and a is the sum of the arm lengths in μ. It multiplies the
K-polynomial in the new ambient space to give the cleared numerator.
The exponent of t is positive for k > 0 even though the second plane
character is u = t⁻¹. -/
def coneMonomial (μ : YoungDiagram) : QQt :=
  macQ ^ armSum μ * macT ^ (μ.size * (μ.size + 1) / 2)

section Fibres

variable {n R s : ℕ}

/-- A direct mask retains each individual clearing level in source, sink order.
The other component records the total margins in sink, source order. -/
abbrev Fibre (n s : ℕ) := ((Fin n × Fin n × Fin s) → ℤ) × Margins n

/-- Retain the mask of direct levels and the two total margins of a flow.
On a feasible flow each mask entry is zero or one. Distinct routings
through the intermediate positions can give the same data. The proposed
resolution assigns generators to these groups. With one intermediate
position each group contains at most one flow by `fibre_injective_one`. -/
def fibre (f : Flow n R s) : Fibre n s :=
  (fun e => f (direct e.1 e.2.1 e.2.2), margins f)

/-- In the one-vertex case the source and sink margins recover the two boundary
arrays after subtraction of the direct mask. There are no internal edges. -/
theorem fibre_injective_one (n s : ℕ) :
    Function.Injective (fibre (n := n) (R := 1) (s := s)) := by
  intro f g h
  have hd : ∀ j i a, f (direct j i a) = g (direct j i a) :=
    fun j i a => congrFun (congrArg Prod.fst h) (j, i, a)
  have hm : margins f = margins g := congrArg Prod.snd h
  funext e
  rcases e with ⟨j,k⟩ | ⟨k,i⟩ | ⟨⟨⟨a,b⟩,hab⟩,t⟩ | ⟨j,i,a⟩
  · have hj := congrFun (congrArg Prod.snd hm) j
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    simp only [direct] at hd
    simp only [margins, sum_filter, Forward, Fintype.sum_sum_type, Fintype.sum_prod_type] at hj
    simpa [graph, hd] using hj
  · have hi := congrFun (congrArg Prod.fst hm) i
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    simp only [direct] at hd
    simp only [margins, sum_filter, Forward, Fintype.sum_sum_type, Fintype.sum_prod_type] at hi
    simpa [graph, hd] using hi
  · exact False.elim ((ne_of_lt hab) (Subsingleton.elim _ _))
  · exact hd j i a

end Fibres

namespace Cone

/-- The number of coordinates in the ambient space 𝒱ₛ of (6), §3 of
`879bab1:notes/macdonald_flow_tangent_cone.md`. With N = |λ|,
k = |μ|, n growing columns and s = μ′₂, this is 2N + k + n²s.
The last term counts labelled direct slots including repeated weights.
`MacdonaldFlow.Cone.Generators.ambient_card` deduces the count from
the character equation and the size condition. -/
def ambientDim (μ ν lam : YoungDiagram) : ℕ :=
  2 * lam.size + μ.size + growingColumns ν lam ^ 2 * μ.colLen 1

/-- Plane weight of a direct slot labelled by source j, sink i and
level p. With j and i replaced by their zero-based physical column
numbers, the exponents of q and u = t⁻¹ are 1 + i − j and
ν.colLen i − λ.colLen j + 1 + p. Its character is u^p Zᵢ Xⱼ.
The edge weight contributes a separate minus sign. The coordinate
acquires ordinary degree one only after applying `addDeg`. -/
def directWeight (ν lam : YoungDiagram) {s : ℕ}
    (e : Fin (growingColumns ν lam) × Fin (growingColumns ν lam) × Fin s) : Weight :=
  let j := column ν lam e.1
  let i := column ν lam e.2.1
  wt2 (1 + (i : ℤ) - j) ((ν.colLen i : ℤ) - lam.colLen j + 1 + e.2.2.val)

/-- The direct-edge representation Dₛ. Slot multiplicities matter even when
different slots have the same character at the physical nodes. -/
def directWeights (ν lam : YoungDiagram) (s : ℕ) : Multiset Weight :=
  univ.val.map (directWeight ν lam (s := s))

/-- The two lists of mixed hook weights M in §4 of
`879bab1:notes/macdonald_flow_tangent_cone.md`. Use arms in λ with
column heights in ν for the first list, and arms in ν with column
heights in λ for the second. Heights and row indices are subtracted
in ℤ so that a relative leg may be negative. `Generators.mixed_char`
computes the character of this multiset for ν ⊆ λ. -/
def mixedWeights (ν lam : YoungDiagram) : Multiset Weight :=
  (lam.cells.val.map fun c => wt2 ((lam.arm c : ℤ) + 1)
    ((c.1 : ℤ) + 1 - ν.colLen c.2)) +
  (ν.cells.val.map fun c => wt2 (-(ν.arm c : ℤ)) ((lam.colLen c.2 : ℤ) - c.1))

/-- A twist of D = End over ℂ of the skew module, using the coefficient weight
of the source cell divided by that of the target cell. -/
def endWeights (ν lam : YoungDiagram) (twist : Weight) : Multiset Weight :=
  ((skew ν lam) ×ˢ (skew ν lam)).val.map fun p => twist + cellWt p.1 - cellWt p.2

/-- The prescribed balance of plane weights for the new coordinates w.
Write V_T for the three Hilbert tangent characters, Dₛ for the direct
slots, M for the mixed hooks, D for the skew endomorphisms and β = q/t.
The equation is `weights(w) + M + qD = V_T + Dₛ + βD`.
Both sides are multisets. Keeping every multiplicity allows cancellation
before specialization, even when a plane character equals one.
`Generators.ambient_bound` proves that the required subtraction is exact
at a point of the union under the size and containment hypotheses. -/
def HasAmbientWeights (μ ν lam : YoungDiagram)
    (w : Fin (ambientDim μ ν lam) → Weight) : Prop :=
  univ.val.map w + mixedWeights ν lam + endWeights ν lam (wt2 1 0) =
    vtWts μ ν lam + directWeights ν lam (μ.colLen 1) + endWeights ν lam (wt2 1 1)

/-- A homogeneous quotient presenting the scheme-theoretic union tangent
cone in the ambient space 𝒱ₛ of (6). Its ring is isomorphic to the
original chart ring modulo the lowest-form ideal. Both directions
preserve the two plane weights and ordinary degree. A new coordinate
can vanish identically on the cone, so this presentation may have
more coordinates than a minimal set of generators.

`nonempty_presentation_of_onUnion` constructs the data from a monomial
point on the union. `nonempty_presentation` obtains that point from
Schur support. Neither construction takes the radical of the cone ideal. -/
structure Presentation (μ ν lam : YoungDiagram) where
  /-- Plane weight of each of the `ambientDim μ ν lam` labelled coordinates. -/
  weight : Fin (ambientDim μ ν lam) → Weight
  /-- The unrefined weights have zero ordinary-degree component. Applying
  `addDeg` therefore puts every coordinate in degree one. -/
  plane : ∀ i, weight i .deg = 0
  /-- The coordinate weights satisfy the mixed-hook and endomorphism balance. -/
  ambient : HasAmbientWeights μ ν lam weight
  /-- Equations in the new coordinates, including any unused coordinates set
  equal to zero. -/
  ideal : Ideal (MvPolynomial (Fin (ambientDim μ ν lam)) ℂ)
  /-- The equations generate an ideal homogeneous for both plane characters
  and ordinary degree together. -/
  homogeneous : IsHomogeneousIdeal (addDeg ∘ weight) ideal
  /-- The algebra isomorphism from the original cone ring to this quotient. -/
  equiv : (MvPolynomial (TVar μ ν lam) ℂ ⧸ tangentConeIdeal (unionIdeal μ ν lam)) ≃ₐ[ℂ]
    (MvPolynomial (Fin (ambientDim μ ν lam)) ℂ ⧸ ideal)
  /-- Images of the original coordinate classes admit homogeneous representatives
  of their original refined weights. -/
  forward : IsEquivariant (wT' μ ν lam) (addDeg ∘ weight) equiv
  /-- The inverse is graded as well, so both presentations have the same
  refined Hilbert function. -/
  backward : IsEquivariant (addDeg ∘ weight) (wT' μ ν lam) equiv.symm

/-- Positivity here comes from retaining ordinary degree on all coordinates. -/
theorem Presentation.positive (A : Presentation μ ν lam) :
    IsPositiveGrading (addDeg ∘ A.weight) :=
  isPositive_of_deg _ fun i => by simp [addDeg, A.plane]

/-- The K-polynomial of the cone in the coordinates of A, evaluated
at the two plane characters (q,t⁻¹). Compute the refined numerator
before forgetting ordinary degree. `UnionCorr.kTC` instead uses the
original chart coordinates. `Presentation.changeAmbient` compares
this value with the relative class `UnionCorr.corrRestrK`, and
`Presentation.coneK_eq` proves independence of the chosen presentation
with the prescribed weights. -/
def Presentation.coneK (A : Presentation μ ν lam) : QQt :=
  kEval macQ macT⁻¹ (kPoly (addDeg ∘ A.weight) A.ideal)

/-- The feasible fibres of the projected lattice polytope. -/
def fibres (μ ν lam : YoungDiagram) :
    Finset (Fibre (growingColumns ν lam) (μ.colLen 1)) :=
  (flows (growingColumns ν lam) (μ.size - μ.length) (μ.colLen 1)).image fibre

/-- The edge numerator of one fibre. In particular it includes the physical
monomial of the common margins and counts each forward vector once. -/
def fibreSum (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram)
    (b : Fibre (growingColumns ν lam) (μ.colLen 1)) : QQt :=
  ∑ f ∈ flows (growingColumns ν lam) (μ.size - μ.length) (μ.colLen 1) with fibre f = b,
    physicalSummand P μ ν lam f

/-- The chosen grouping leaves the cleared numerator unchanged. -/
theorem sum_fibreSum (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) :
    ∑ b ∈ fibres μ ν lam, fibreSum P μ ν lam b = clearedNumerator P μ ν lam :=
  sum_fiberwise_of_maps_to (g := fibre) (fun _ h => mem_image_of_mem _ h) _

/-- A generator has a feasible direct mask and total margins. This records no
choice of return table. Multiple generators can lie over a single fibre. -/
abbrev Labelling (μ ν lam : YoungDiagram) (F : FreeTerms) :=
  F.Generator → ↥(fibres μ ν lam)

/-- Remove the direct edges from the margins to recover the two totals
routed through the intermediate vertices. -/
def through {n s : ℕ} (b : Fibre n s) : Margins n :=
  (fun i => b.2.1 i - ∑ j, ∑ a, b.1 (j, i, a),
   fun j => b.2.2 j - ∑ i, ∑ a, b.1 (j, i, a))

/-- Exterior degree and refined weight of the occupied direct slots.
Each slot occurs at most once in a feasible forward flow. -/
def maskShift (ν lam : YoungDiagram) {s : ℕ}
    (b : Fibre (growingColumns ν lam) s) : ℕ × Weight :=
  let mask := univ.filter fun e => b.1 e ≠ 0
  (mask.card, ∑ e ∈ mask, addDeg (directWeight ν lam e))

/-- The direct edges act on the generator list as exterior generators.
At fixed through margins, one multiset of homological degrees and refined
weights works for every feasible mask. Its translation is required before
taking alternating signs, as in Theorem 1 of the resolution note. This is
an additional conjectural constraint for larger blocks. -/
def ExteriorLabels {F : FreeTerms} (L : Labelling μ ν lam F) : Prop :=
  ∃ base : Margins (growingColumns ν lam) → Multiset (ℕ × Weight),
    ∀ b ∈ fibres μ ν lam,
      (F.generators.filter fun g => (L g).val = b).val.map
        (fun g => (g.1, F.shift g.1 g.2)) =
      (base (through b)).map (fun p => p + maskShift ν lam b)

/-- The signed character of the generators assigned to a particular fibre. -/
def fibreEuler {F : FreeTerms} (L : Labelling μ ν lam F)
    (b : Fibre (growingColumns ν lam) (μ.colLen 1)) : QQt :=
  ∑ g ∈ F.generators with (L g).val = b, F.signedMonomial macQ macT⁻¹ g

/-- For each feasible direct mask and pair of total margins, require the
sum of the physical flow weights to equal m_μ times the alternating
character of the generators assigned to that group. This is stronger
than the total K-polynomial identity. When R = 1 each equation concerns
a single flow by `fibre_injective_one`. With more vertices the grouping
allows cancellation between different routings. -/
def RealizesWeights {F : FreeTerms} (L : Labelling μ ν lam F)
    (P : YoungDiagram → SymFun QQt) : Prop :=
  ∀ b ∈ fibres μ ν lam, fibreSum P μ ν lam b = coneMonomial μ * fibreEuler L b

/-- Each fibre identity forces integrality before summing different masks or
different margins. The witness has coefficients in ℤ, even though the
individual flow weights and the specialization live in ℚ(q,t). -/
theorem RealizesWeights.integral_fibre {F : FreeTerms} {L : Labelling μ ν lam F}
    {P : YoungDiagram → SymFun QQt} (h : RealizesWeights L P)
    {b : Fibre (growingColumns ν lam) (μ.colLen 1)} (hb : b ∈ fibres μ ν lam) :
    ∃ p : TorusLaurent, (specializeTorusLaurent p : QQt) = fibreSum P μ ν lam b := by
  let τ : ℕ := μ.size * (μ.size + 1) / 2
  let mono : TorusLaurent := AddMonoidAlgebra.single
    (armSum μ, -(τ : ℤ)) 1
  let term (g : F.Generator) : TorusLaurent := (-1)^g.1 *
    AddMonoidAlgebra.single (F.shift g.1 g.2 .e1, F.shift g.1 g.2 .e2) 1
  refine ⟨mono * ∑ g ∈ F.generators with (L g).val = b, term g, ?_⟩
  rw [h b hb, map_mul, Subalgebra.coe_mul]
  congr 1
  · simp only [mono, specializeTorusLaurent_single, neg_neg, zpow_natCast]
    rfl
  · let ev := MacCongruence.laurentQt.val.toRingHom.comp specializeTorusLaurent.toRingHom
    change ev (∑ g ∈ F.generators with (L g).val = b, term g) = _
    rw [map_sum]
    unfold fibreEuler
    refine sum_congr rfl fun g _ => ?_
    change (specializeTorusLaurent (term g) : QQt) = _
    simp [term, specializeTorusLaurent_single, FreeTerms.signedMonomial, mul_assoc]

/-- Equation (4) of `879bab1:notes/macdonald_flow_tangent_cone.md`, §1,
for one presentation and one Macdonald family. At the physical nodes
the cleared sum 𝒩ₛ(T) equals m_μ times the K-polynomial in 𝒱ₛ.
This compares totals after specialization to the plane torus.
`RealizesWeights` would require an identity for each fibre of a
labelled resolution. -/
def AmbientIdentity (A : Presentation μ ν lam) (P : YoungDiagram → SymFun QQt) : Prop :=
  clearedNumerator P μ ν lam = coneMonomial μ * A.coneK

/-- A labelled exact resolution proves the K-polynomial formula in its
own ambient space. No cancellation or division by a physical Euler factor
is needed, even if an individual direct slot has trivial weight. -/
theorem ambientIdentity_of_resolution {A : Presentation μ ν lam} {F : FreeTerms}
    (D : FreeTerms.Resolution (addDeg ∘ A.weight) A.ideal F)
    {L : Labelling μ ν lam F} {P : YoungDiagram → SymFun QQt}
    (h : RealizesWeights L P) : AmbientIdentity A P := by
  unfold AmbientIdentity Presentation.coneK
  rw [← sum_fibreSum, D.kEval_eq_sum A.positive]
  calc
    _ = ∑ b ∈ fibres μ ν lam, coneMonomial μ * fibreEuler L b := sum_congr rfl h
    _ = _ := by
      rw [← mul_sum]
      exact congrArg (coneMonomial μ * ·) (sum_fiberwise_of_maps_to
        (g := fun g => (L g).val) (fun g _ => (L g).property) _)

/-- Restoring the common endpoint factor to an ambient identity expresses
`endpointSum` through the K-polynomial of A. This algebraic rewrite
needs no assumption on P. For a Macdonald family, positive first
input, matching sizes and ν ⊆ λ, the pairing comparison is
`MacdonaldFlow.macPair_eq_prefactor_mul_latticeSum`. -/
theorem AmbientIdentity.endpointSum_eq {A : Presentation μ ν lam}
    {P : YoungDiagram → SymFun QQt} (h : AmbientIdentity A P) :
    endpointSum P μ ν lam =
      prefactor ν lam (μ.colLen 1) * (coneMonomial μ * A.coneK) := by
  rw [endpointSum_eq_prefactor_mul, show clearedNumerator P μ ν lam = _ from h]

/-- For every Schur-supported triple with nonempty inputs there is a
graded presentation A of the actual cone for which (4) holds for
every Macdonald family P. The order of the quantifiers fixes the
geometry before P is supplied. See `ambientSpaceTheorem_holds` in
`MacdonaldFlowAmbient` for the proof and `triangle_exists` for
equations (1), (3) and (4) together. -/
def AmbientSpaceTheorem : Prop :=
  ∀ μ ν lam : YoungDiagram, 0 < μ.size → 0 < ν.size → Supported μ ν lam →
    ∃ A : Presentation μ ν lam, ∀ P : YoungDiagram → SymFun QQt,
      IsMacdonaldP macQ macT P → AmbientIdentity A P

/-- For this triple, require one graded free resolution of the cone
in a prescribed presentation, with a labelling by direct masks and
margins. `ExteriorLabels` fixes how the generator lists change with
the mask. `RealizesWeights` tests the alternating characters for every
Macdonald family, one fibre at a time. The same resolution and labels
must work in all these tests. Minimality is not required. -/
def HasFlowResolution (μ ν lam : YoungDiagram) : Prop :=
  ∃ (A : Presentation μ ν lam) (F : FreeTerms) (L : Labelling μ ν lam F),
    Nonempty (FreeTerms.Resolution (addDeg ∘ A.weight) A.ideal F) ∧ ExteriorLabels L ∧
    ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P → RealizesWeights L P

/-- The flow resolution conjecture for all Schur-supported triples with
nonempty inputs, including multiplicities above one. This extends the
three-corner construction of `879bab1:notes/macdonald_flow_resolution.md`,
§6. The grouping for several vertices is proposed here. -/
def FlowResolutionConjecture : Prop :=
  ∀ μ ν lam : YoungDiagram, 0 < μ.size → 0 < ν.size → Supported μ ν lam →
    HasFlowResolution μ ν lam

/-- A labelled resolution as in `FlowResolutionConjecture` implies
the ambient theorem by adding the fibre identities and using exactness.
This direction needs no comparison with the Macdonald pairing.
The independent proof `ambientSpaceTheorem_holds` uses no resolution
hypothesis. -/
theorem ambientSpaceTheorem_of_flowResolutionConjecture
    (h : FlowResolutionConjecture) : AmbientSpaceTheorem := by
  intro μ ν lam hμ hν hs
  obtain ⟨A, F, L, ⟨D⟩, _, hw⟩ := h μ ν lam hμ hν hs
  exact ⟨A, fun P hP => ambientIdentity_of_resolution D (hw P hP)⟩

end Cone
end MacdonaldFlow
