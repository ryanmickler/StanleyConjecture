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

Both existence statements are propositions. The implication from the resolution
to the ambient identity uses no comparison with the Macdonald pairing.
-/

noncomputable section

open MvPolynomial Geo UnionCorr UnionCorr.Windowing SymFun Finset

namespace MacdonaldFlow

/-- Schur support means positive ordinary Littlewood–Richardson coefficient.
The restriction to two nonempty inputs is imposed separately. -/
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

/-- The physical summand in (2) of the ambient note, without the endpoint factor.
It uses the edge and block weights and the projected forward coordinates. -/
def physicalSummand (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram)
    (f : TripleForward μ ν lam → ℤ) : QQt :=
  signedWeight P μ f * kernel (Xnode ν lam) (Znode ν lam) (margins f)

/-- The cleared numerator at the physical nodes. The choice of a bounded return
table is only a feasibility condition on each lattice point. -/
def clearedNumerator (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : QQt :=
  latticeSum (physicalSummand P μ ν lam)

/-- The hook ratio and endpoint correction multiply the entire numerator once. -/
theorem endpointSum_eq_prefactor_mul (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) :
    endpointSum P μ ν lam = prefactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam :=
  rfl

/-- The common monomial in (4) of the ambient note, with k equal to the size of μ. -/
def coneMonomial (μ : YoungDiagram) : QQt :=
  macQ ^ armSum μ * macT ^ (μ.size * (μ.size + 1) / 2)

section Fibres

variable {n R s : ℕ}

/-- A direct mask retains each individual clearing level in source, sink order.
The other component records the total margins in sink, source order. -/
abbrev Fibre (n s : ℕ) := ((Fin n × Fin n × Fin s) → ℤ) × Margins n

/-- Forget only the distribution through intermediate vertices. -/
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

/-- Ambient coordinate count from (6). The codimension inside this space is
k plus one for each direct edge, since the union cone has dimension 2|λ|. -/
def ambientDim (μ ν lam : YoungDiagram) : ℕ :=
  2 * lam.size + μ.size + growingColumns ν lam ^ 2 * μ.colLen 1

/-- The physical torus weight of a direct slot with source j, sink i and level p.
The exponents use the physical column labels, with row indices starting at zero. -/
def directWeight (ν lam : YoungDiagram) {s : ℕ}
    (e : Fin (growingColumns ν lam) × Fin (growingColumns ν lam) × Fin s) : Weight :=
  let j := column ν lam e.1
  let i := column ν lam e.2.1
  wt2 (1 + (i : ℤ) - j) ((ν.colLen i : ℤ) - lam.colLen j + 1 + e.2.2.val)

/-- The direct-edge representation Dₛ. Slot multiplicities matter even when
different slots have the same character at the physical nodes. -/
def directWeights (ν lam : YoungDiagram) (s : ℕ) : Multiset Weight :=
  univ.val.map (directWeight ν lam (s := s))

/-- The mixed hook character M in §4 of the ambient note. Relative legs can be
negative outside a diagram, so column height minus row index is computed in ℤ. -/
def mixedWeights (ν lam : YoungDiagram) : Multiset Weight :=
  (lam.cells.val.map fun c => wt2 ((lam.arm c : ℤ) + 1)
    ((c.1 : ℤ) + 1 - ν.colLen c.2)) +
  (ν.cells.val.map fun c => wt2 (-(ν.arm c : ℤ)) ((lam.colLen c.2 : ℤ) - c.1))

/-- A twist of D = End over ℂ of the skew module, using the coefficient weight
of the source cell divided by that of the target cell. -/
def endWeights (ν lam : YoungDiagram) (twist : Weight) : Multiset Weight :=
  ((skew ν lam) ×ˢ (skew ν lam)).val.map fun p => twist + cellWt p.1 - cellWt p.2

/-- The character of the new ambient space, expressed without virtual subtraction.
Equation (10) and the trace identity in §3 give Vₛ + M + qD = V_T + Dₛ + βD.
The total degree of each ambient variable is one. -/
def HasAmbientWeights (μ ν lam : YoungDiagram)
    (w : Fin (ambientDim μ ν lam) → Weight) : Prop :=
  univ.val.map w + mixedWeights ν lam + endWeights ν lam (wt2 1 0) =
    vtWts μ ν lam + directWeights ν lam (μ.colLen 1) + endWeights ν lam (wt2 1 1)

/-- A presentation of the scheme-theoretic union tangent cone in the prescribed
ambient representation. Equivariance for the refined grading in both directions
keeps ordinary degree as well as the two torus weights. The quotient by the
lowest-form ideal is used without taking its radical. -/
structure Presentation (μ ν lam : YoungDiagram) where
  weight : Fin (ambientDim μ ν lam) → Weight
  plane : ∀ i, weight i .deg = 0
  ambient : HasAmbientWeights μ ν lam weight
  ideal : Ideal (MvPolynomial (Fin (ambientDim μ ν lam)) ℂ)
  homogeneous : IsHomogeneousIdeal (addDeg ∘ weight) ideal
  equiv : (MvPolynomial (TVar μ ν lam) ℂ ⧸ tangentConeIdeal (unionIdeal μ ν lam)) ≃ₐ[ℂ]
    (MvPolynomial (Fin (ambientDim μ ν lam)) ℂ ⧸ ideal)
  forward : IsEquivariant (wT' μ ν lam) (addDeg ∘ weight) equiv
  backward : IsEquivariant (addDeg ∘ weight) (wT' μ ν lam) equiv.symm

/-- Positivity here comes from retaining ordinary degree on all coordinates. -/
theorem Presentation.positive (A : Presentation μ ν lam) :
    IsPositiveGrading (addDeg ∘ A.weight) :=
  isPositive_of_deg _ fun i => by simp [addDeg, A.plane]

/-- The K-polynomial in the new embedding at the physical torus. The ambient
chart K-polynomial `UnionCorr.kTC` uses a different set of variables. -/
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

/-- Require the prescribed signed edge sum separately over each direct mask
and pair of margins. With one vertex, each equation concerns just one flow
by `fibre_injective_one`. This condition fixes the monomial on the Euler side. -/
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

/-- The identity for the specified embedding, with the physical torus
specialization and the monomial of (4) in the ambient note. -/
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

/-- Restoring the prefactor evaluates the concrete endpoint expression.
Identifying this expression with the Macdonald pairing is a separate question. -/
theorem AmbientIdentity.endpointSum_eq {A : Presentation μ ν lam}
    {P : YoungDiagram → SymFun QQt} (h : AmbientIdentity A P) :
    endpointSum P μ ν lam =
      prefactor ν lam (μ.colLen 1) * (coneMonomial μ * A.coneK) := by
  rw [endpointSum_eq_prefactor_mul, show clearedNumerator P μ ν lam = _ from h]

/-- The ambient theorem of `879bab1:notes/macdonald_flow_tangent_cone.md`,
§1, (4). The geometry is chosen before a Macdonald family is supplied.
See `MacdonaldFlow.Cone.ambientSpaceTheorem_holds` in
`MacdonaldFlowAmbient` for the proof. -/
def AmbientSpaceTheorem : Prop :=
  ∀ μ ν lam : YoungDiagram, 0 < μ.size → 0 < ν.size → Supported μ ν lam →
    ∃ A : Presentation μ ν lam, ∀ P : YoungDiagram → SymFun QQt,
      IsMacdonaldP macQ macT P → AmbientIdentity A P

/-- Proposed resolution for one triple. Its terms must admit a single
equivariant free resolution of the actual tangent cone in the specified
ambient space. The exterior labels and fibre identities constrain that
resolution for every Macdonald family. Minimality is not required. -/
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

/-- The general resolution conjecture implies the ambient theorem. The proof
uses exactness and the fibre identities alone. Existence of the resolution
remains an explicit hypothesis. -/
theorem ambientSpaceTheorem_of_flowResolutionConjecture
    (h : FlowResolutionConjecture) : AmbientSpaceTheorem := by
  intro μ ν lam hμ hν hs
  obtain ⟨A, F, L, ⟨D⟩, _, hw⟩ := h μ ν lam hμ hν hs
  exact ⟨A, fun P hP => ambientIdentity_of_resolution D (hw P hP)⟩

end Cone
end MacdonaldFlow
