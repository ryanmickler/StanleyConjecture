import StanleyConj.MacdonaldFlowResolution
import StanleyConj.MacdonaldFlowWeights
import StanleyConj.SchurLittlewoodRichardson
import StanleyConj.Homogeneity
import StanleyConj.UnionMacWalls

/-!
# The cleared numerator, graded presentations of the union tangent cone and the flow resolution conjecture

This module states the ambient theorem, equation (4) of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1, and a
stronger statement about free resolutions. For a triple T = (μ, ν; λ) with s := μ′₂, the
ambient theorem says

  𝒩_s(T) = m_μ · K_{𝒱_s}(TC_T),

where 𝒩_s(T) is the cleared numerator (`MacdonaldFlow.clearedNumerator`),
m_μ := q^{a(μ)} t^{k(k+1)/2} (`MacdonaldFlow.coneMonomial`), and
K_{𝒱_s}(TC_T) is the K-polynomial of the union tangent cone in a second
ambient space 𝒱_s. The module defines:

* Schur support (`MacdonaldFlow.SchurSupported`), 𝒩_s(T) and m_μ;
* the prescribed weights of 𝒱_s (`MacdonaldFlow.Cone.ambientDim`,
  `MacdonaldFlow.Cone.directWeights`, `MacdonaldFlow.Cone.mixedWeights`,
  `MacdonaldFlow.Cone.endWeights`, `MacdonaldFlow.Cone.HasAmbientWeights`);
* graded presentations of the cone in 𝒱_s (`MacdonaldFlow.Cone.Presentation`)
  and their K-polynomial (`MacdonaldFlow.Cone.Presentation.coneK`);
* the identity (4) for one presentation (`MacdonaldFlow.Cone.AmbientIdentity`)
  and the ambient theorem as a statement (`MacdonaldFlow.Cone.AmbientSpaceTheorem`),
  which `MacdonaldFlow.Cone.ambientSpaceTheorem_holds` in `MacdonaldFlowAmbient`
  proves;
* the flow resolution conjecture (`MacdonaldFlow.Cone.FlowResolutionConjecture`),
  which asks for a graded free resolution of the cone whose generators are
  assigned to the fibres of the flows, a fibre being a direct mask
  together with a pair of margins.

The module proves that the conjecture implies the ambient theorem
(`MacdonaldFlow.Cone.ambientSpaceTheorem_of_flowResolutionConjecture`), by
summing the identities of the fibres. The proof of the ambient theorem in
`MacdonaldFlowAmbient` does not use the conjecture. The conjecture groups
flows into fibres because the weight of a single flow need not be a
Laurent polynomial (`notes/inprogress/macdonald_flow_polytope/one_vertex_resolution.md`,
§9). For one intermediate position each fibre contains one flow
(`MacdonaldFlow.fibre_injective_one`).

## Notation

* T = (μ, ν; λ) with k := |μ| and N := |λ|. Diagrams are in French notation;
  Lean numbers rows and columns from zero. A cell (r, c) lies in row r and
  column c and has weight wt(r, c) := q^c u^r (`UnionCorr.cellWt`).
* n is the number of growing columns, the columns of λ that contain a cell
  of λ/ν, and s := μ′₂ is the length of the second column of μ. For the
  i-th growing column, b_i is its column index, V_i and L_i are its
  lengths in ν and λ, and h_i := L_i − V_i.
* The plane torus acts on x and y with weights q and u := t⁻¹; β := qu.
  A weight (`MacdonaldFlow.Weight`) is a plane weight together with an
  ordinary degree. Adding ordinary degree one to a plane weight (`addDeg`)
  gives the refined weight of a coordinate.
* The physical nodes are Z_i := q^{1+b_i} u^{1+V_i} and
  X_j := q^{−b_j} u^{−L_j} (`Znode`, `Xnode`).
* V_T is the tangent space at the monomial triple of the product of the
  Hilbert schemes of |μ|, |ν| and |λ| points, and TC_T is the
  scheme-theoretic tangent cone at that point of the union correspondence,
  computed in Haiman's chart as the ideal of lowest forms of the union ideal.
* W := I_ν/I_λ is the skew module, with basis the cells of λ/ν. D is the
  multiset of weights wt(a)/wt(b) of End_ℂ(W), over ordered pairs of cells,
  and qD and βD are its twists by q and β. D_s is the multiset of the
  weights u^p Z_i X_j of the n²s direct slots, for sinks i, sources j and
  levels 0 ≤ p < s, and M is the multiset of mixed hook weights. The
  character equation of 𝒱_s is 𝒱_s + M + qD = V_T + D_s + βD.
* K-polynomials are evaluated at (q, t⁻¹).

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1, (2) and
(4), §2, (5), §3, (6), and §4 for M;
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, sections
"The three equalities" and "Constructing the presentation";
`notes/inprogress/macdonald_flow_polytope/one_vertex_resolution.md`, §1,
Theorem 1, §6 and §9 for the conjecture.
-/

noncomputable section

open MvPolynomial Geo UnionCorr UnionCorr.Windowing SymFun Finset

namespace MacdonaldFlow

/-- Schur support of the triple (μ, ν; λ): the ordinary Littlewood–Richardson
coefficient, the coefficient of s_λ in s_μ s_ν, is positive. Coefficients
greater than one are allowed. Schur support implies |μ| + |ν| = |λ|
(`SchurSupported.size`) and μ, ν ⊆ λ (`MacdonaldFlow.SchurSupported.diagrams_le`).
Nonemptiness of the inputs is a separate hypothesis wherever it is used.
The flow polytope and the pairing formula are defined for all triples. -/
def SchurSupported (μ ν lam : YoungDiagram) : Prop := 0 < lrCoeff μ ν lam

variable {μ ν lam : YoungDiagram}

/-- A Schur-supported triple satisfies |μ| + |ν| = |λ|. -/
theorem SchurSupported.size (h : SchurSupported μ ν lam) : μ.size + ν.size = lam.size :=
  lrCoeff_ne_zero_size (ne_of_gt h)

/-- Schur support holds exactly when there is a Littlewood–Richardson tableau
of shape λ/μ and content ν. This uses `SchurFacts.lrCoeff_eq_card_tableaux`,
which is Stanley, *Enumerative Combinatorics*, vol. 2 (1999),
Theorem A1.3.3, p. 432. -/
theorem supported_iff_tableau_count (μ ν lam : YoungDiagram) :
    SchurSupported μ ν lam ↔ 0 < Nat.card (SchurFacts.LRTableaux μ ν lam) := by
  rw [SchurSupported, SchurFacts.lrCoeff_eq_card_tableaux]
  norm_cast

/-- The summand W_μ(f) Z^{r(f)} X^{c(f)} of 𝒩_s(T) in (2) of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1: the signed
edge and block weight W_μ(f) (`signedWeight`), which depends on the whole
forward flow f, times the monomial of the margins (r, c) of f at the
physical nodes (`marginMonomial`). The endpoint factor E_s is not
included. -/
def physicalSummand (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram)
    (f : TripleForward μ ν lam → ℤ) : QQt :=
  signedWeight P μ f * marginMonomial (Xnode ν lam) (Znode ν lam) (margins f)

/-- The cleared numerator 𝒩_s(T) of T = (μ, ν; λ), with s = μ′₂: the sum of
the summands W_μ(f) Z^{r(f)} X^{c(f)} over the integral points f of the
projected polytope 𝒫_{n,R,s}, where R := |μ| − μ′₁, each forward flow
counted once. The number of return tables of a flow does not enter, and
E_s is not included. Multiplying by E_s gives the lattice sum with
endpoint factor (`endpointSum_eq_endpointFactor_mul`).

`MacdonaldFlow.clearedNumerator_eq_shiftNumerator` proves, for all diagrams,
that 𝒩_s(T) equals the shift numerator (`MacdonaldFlow.shiftNumerator`),
the sum over the words of the first-column expansion of μ of the shift
sums of the cleared product, also when E_s = 0. On Schur support with
nonempty inputs,
`MacdonaldFlow.Cone.ambientSpaceTheorem_holds` proves that 𝒩_s(T) is m_μ
times the K-polynomial of the union tangent cone in 𝒱_s. -/
def clearedNumerator (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : QQt :=
  latticeSum (physicalSummand P μ ν lam)

/-- The lattice sum with endpoint factor (`endpointSum`) is E_s · 𝒩_s(T). This
holds by definition. -/
theorem endpointSum_eq_endpointFactor_mul (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) :
    endpointSum P μ ν lam = endpointFactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam :=
  rfl

/-- The monomial m_μ := q^{a(μ)} t^{k(k+1)/2} of (4) in
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1, where
k = |μ| and a(μ) is the sum of the arm lengths of the cells of μ
(`UnionCorr.armSum`). In (4), m_μ times the K-polynomial in 𝒱_s is the
cleared numerator. The exponent of t is positive for k > 0, although the
second plane character is u = t⁻¹. -/
def coneMonomial (μ : YoungDiagram) : QQt :=
  macQ ^ armSum μ * macT ^ (μ.size * (μ.size + 1) / 2)

section Fibres

variable {n R s : ℕ}

/-- The data of a fibre: an integer for each direct edge, indexed by source,
sink and level, and a pair of margins (sink totals, source totals). -/
abbrev Fibre (n s : ℕ) := ((Fin n × Fin n × Fin s) → ℤ) × Margins n

/-- The fibre of a flow f: its values on the direct edges (the direct mask)
and its margins (r, c). For an integral point f of 𝒫_{n,R,s} (`flows n R s`)
each direct value is 0 or 1. Different routings through the R intermediate
positions can have the same fibre.
`MacdonaldFlow.Cone.FlowResolutionConjecture` assigns free generators to
fibres. For one position (R = 1) the fibre determines the flow, by
`fibre_injective_one`. -/
def fibre (f : Flow n R s) : Fibre n s :=
  (fun e => f (direct e.1 e.2.1 e.2.2), margins f)

/-- For one position (R = 1), every integer forward vector is determined by
its fibre. The value on the boundary edge from source j to the position is
c_j minus the direct values at j, the value on the boundary edge from the
position to sink i is r_i minus the direct values at i, and there are no
internal edges. -/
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

/-- The dimension 2N + k + n²s of the ambient space 𝒱_s of (6) in
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §3, with
N = |λ|, k = |μ|, n the number of growing columns and s = μ′₂. The term n²s
counts the direct slots, with slots of equal weight counted separately.
`MacdonaldFlow.Cone.Generators.ambient_card` proves that the multiset
(V_T + D_s + βD) − qD − M (`ambientWeights`) has this many elements when it
satisfies the character equation and |μ| + |ν| = |λ|. -/
def ambientDim (μ ν lam : YoungDiagram) : ℕ :=
  2 * lam.size + μ.size + growingColumns ν lam ^ 2 * μ.colLen 1

/-- The plane weight of the direct slot (j, i, p) with source j, sink i and
level p. If the j-th and i-th growing columns are the columns b_j and b_i
(counted from zero), the weight is q^{1 + b_i − b_j} u^{V_i − L_j + 1 + p},
where V_i is the length of column b_i in ν and L_j the length of column b_j
in λ. Evaluated at (q, t), this is u^p Z_i X_j
(`MacdonaldFlow.Cone.directWeight_eval`). The sign of the direct edge
weight is not part of the weight. The weight has ordinary degree zero. -/
def directWeight (ν lam : YoungDiagram) {s : ℕ}
    (e : Fin (growingColumns ν lam) × Fin (growingColumns ν lam) × Fin s) : Weight :=
  let j := column ν lam e.1
  let i := column ν lam e.2.1
  wt2 (1 + (i : ℤ) - j) ((ν.colLen i : ℤ) - lam.colLen j + 1 + e.2.2.val)

/-- The multiset D_s of the weights of the n²s direct slots with s levels
(the representation D_s of `ambient_theorem.md`, §2). Slots of equal
weight are counted separately. -/
def directWeights (ν lam : YoungDiagram) (s : ℕ) : Multiset Weight :=
  univ.val.map (directWeight ν lam (s := s))

/-- The multiset M of mixed hook weights of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4: the
weights q^{a_λ(z)+1} u^{−l_ν(z)} for the cells z of λ and
q^{−a_ν(z)} u^{l_λ(z)+1} for the cells z of ν. Here a_ρ(z) is the arm of z
in ρ, and for z in row r and column c the leg relative to ρ is
l_ρ(z) := (length of column c of ρ) − r − 1, computed in ℤ, so it is
negative when z lies above column c of ρ. `Generators.mixed_char` computes
the character of M for ν ⊆ λ. -/
def mixedWeights (ν lam : YoungDiagram) : Multiset Weight :=
  (lam.cells.val.map fun c => wt2 ((lam.arm c : ℤ) + 1)
    ((c.1 : ℤ) + 1 - ν.colLen c.2)) +
  (ν.cells.val.map fun c => wt2 (-(ν.arm c : ℤ)) ((lam.colLen c.2 : ℤ) - c.1))

/-- The weights of End_ℂ(W) twisted by d: for each ordered pair (a, b) of cells
of λ/ν, the weight d · wt(a)/wt(b). The twists d = q and d = β give qD
and βD. -/
def endWeights (ν lam : YoungDiagram) (twist : Weight) : Multiset Weight :=
  ((skew ν lam) ×ˢ (skew ν lam)).val.map fun p => twist + cellWt p.1 - cellWt p.2

/-- The weights w of the coordinates of 𝒱_s satisfy the character equation of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §3, as an
equality of multisets:

  {w} + M + qD = V_T + D_s + βD,

where {w} is the multiset of the values of w, V_T is the multiset of
tangent weights of the three Hilbert schemes at the monomial ideals
(`vtWts`), D_s the direct slots with s = μ′₂, M the mixed hooks, and qD and
βD the twists of End_ℂ(W). Comparing multisets keeps all multiplicities,
also that of the trivial character, and the equation determines {w}: it is
the multiset difference (V_T + D_s + βD) − qD − M (`ambientWeights`,
`HasAmbientWeights.weights_eq`). If the monomial point lies on the union
correspondence, the inputs are nonempty, ν ⊆ λ and |μ| + |ν| = |λ|, then
`Generators.ambient_bound` proves that this multiset difference satisfies
the equation. -/
def HasAmbientWeights (μ ν lam : YoungDiagram)
    (w : Fin (ambientDim μ ν lam) → Weight) : Prop :=
  univ.val.map w + mixedWeights ν lam + endWeights ν lam (wt2 1 0) =
    vtWts μ ν lam + directWeights ν lam (μ.colLen 1) + endWeights ν lam (wt2 1 1)

/-- A graded presentation of the scheme-theoretic union tangent cone TC_T in
the ambient space 𝒱_s of (6) in `ambient_theorem.md`, §3. It consists of
coordinate weights satisfying the character equation (`HasAmbientWeights`),
an ideal of the polynomial ring in 2N + k + n²s variables that is homogeneous for
the plane weights and ordinary degree, and a ℂ-algebra isomorphism from the
ring of TC_T in Haiman's chart (the chart polynomial ring modulo the ideal
of lowest forms of the union ideal) to the new quotient. The isomorphism
and its inverse send each coordinate to the class of a linear form of the
same plane weight. A new coordinate can vanish on the cone, so the number
of coordinates can exceed the minimal number of generators. The ideal of
lowest forms is used without passing to its radical.

`nonempty_presentation_of_onUnion` constructs a presentation when the
monomial point lies on the union, and `nonempty_presentation` constructs
one from Schur support. -/
structure Presentation (μ ν lam : YoungDiagram) where
  /-- The plane weight of each of the 2N + k + n²s coordinates. -/
  weight : Fin (ambientDim μ ν lam) → Weight
  /-- Each weight has ordinary degree zero, so the refined weight of every
  coordinate has ordinary degree one. -/
  plane : ∀ i, weight i .deg = 0
  /-- The weights satisfy the character equation (`HasAmbientWeights`). -/
  ambient : HasAmbientWeights μ ν lam weight
  /-- The equations of the cone in the new coordinates, including the
  equations that set unused coordinates to zero. -/
  ideal : Ideal (MvPolynomial (Fin (ambientDim μ ν lam)) ℂ)
  /-- The ideal is homogeneous for the plane weights and ordinary degree
  together. -/
  homogeneous : IsHomogeneousIdeal (addDeg ∘ weight) ideal
  /-- The ℂ-algebra isomorphism from the ring of TC_T in Haiman's chart to
  the new quotient ring. -/
  equiv : (MvPolynomial (TVar μ ν lam) ℂ ⧸ tangentConeIdeal (unionIdeal μ ν lam)) ≃ₐ[ℂ]
    (MvPolynomial (Fin (ambientDim μ ν lam)) ℂ ⧸ ideal)
  /-- The isomorphism sends each chart coordinate to the class of a
  homogeneous polynomial of the same refined weight. -/
  forward : IsEquivariant (wT' μ ν lam) (addDeg ∘ weight) equiv
  /-- The inverse sends each new coordinate to the class of a homogeneous
  polynomial of the same refined weight, so the two quotient rings have
  the same refined Hilbert function. -/
  backward : IsEquivariant (addDeg ∘ weight) (wT' μ ν lam) equiv.symm

/-- The refined grading of a presentation is positive, since every coordinate
has ordinary degree one. -/
theorem Presentation.positive (A : Presentation μ ν lam) :
    IsPositiveGrading (addDeg ∘ A.weight) :=
  isPositive_of_deg _ fun i => by simp [addDeg, A.plane]

/-- The K-polynomial K_{𝒱_s}(TC_T) of the cone in the coordinates of A,
evaluated at (q, t⁻¹). The numerator is computed for the refined grading
by plane weight and ordinary degree, and the ordinary degree is forgotten
only in the evaluation. `UnionCorr.kTC` is the K-polynomial in the chart
coordinates. `Presentation.changeAmbient` compares this value with the
relative K-polynomial K_{V_T}(TC_T) (`UnionCorr.corrRestrK`), and
`Presentation.coneK_eq` proves that it does not depend on the presentation
A. -/
def Presentation.coneK (A : Presentation μ ν lam) : QQt :=
  kEval macQ macT⁻¹ (kPoly (addDeg ∘ A.weight) A.ideal)

/-- The finite set of fibres of the integral points of 𝒫_{n,R,s} for the triple. -/
def fibres (μ ν lam : YoungDiagram) :
    Finset (Fibre (growingColumns ν lam) (μ.colLen 1)) :=
  (flows (growingColumns ν lam) (μ.size - μ.length) (μ.colLen 1)).image fibre

/-- The fibre sum of b: the sum of the summands W_μ(f) Z^{r(f)} X^{c(f)} of
𝒩_s(T) over the integral points f with fibre b. These flows have the same
margins and hence the same node monomial. Each forward flow is counted
once. -/
def fibreSum (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram)
    (b : Fibre (growingColumns ν lam) (μ.colLen 1)) : QQt :=
  ∑ f ∈ flows (growingColumns ν lam) (μ.size - μ.length) (μ.colLen 1) with fibre f = b,
    physicalSummand P μ ν lam f

/-- The fibre sums over all fibres add up to the cleared numerator 𝒩_s(T). -/
theorem sum_fibreSum (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) :
    ∑ b ∈ fibres μ ν lam, fibreSum P μ ν lam b = clearedNumerator P μ ν lam :=
  sum_fiberwise_of_maps_to (g := fibre) (fun _ h => mem_image_of_mem _ h) _

/-- An assignment of a fibre of the triple to each generator of the free
modules F. It records no return table, and several generators can be
assigned to one fibre. -/
abbrev Labelling (μ ν lam : YoungDiagram) (F : FreeTerms) :=
  F.Generator → ↥(fibres μ ν lam)

/-- The through margins of a fibre: its margins minus the contributions of
its direct edges, that is, the sink and source totals of the flow that
passes through the positions. -/
def through {n s : ℕ} (b : Fibre n s) : Margins n :=
  (fun i => b.2.1 i - ∑ j, ∑ a, b.1 (j, i, a),
   fun j => b.2.2 j - ∑ i, ∑ a, b.1 (j, i, a))

/-- The number of occupied direct slots of a fibre b, those with nonzero
value, and the sum of their refined weights, each a plane weight in
ordinary degree one. On a flow each direct value is 0 or 1. -/
def maskShift (ν lam : YoungDiagram) {s : ℕ}
    (b : Fibre (growingColumns ν lam) s) : ℕ × Weight :=
  let mask := univ.filter fun e => b.1 e ≠ 0
  (mask.card, ∑ e ∈ mask, addDeg (directWeight ν lam e))

/-- The exterior condition on a labelling L: for each pair of through margins
there is one multiset of pairs (homological degree, refined weight) such
that, for every fibre b, the generators assigned to b have exactly these
pairs, each translated by the number and the total weight of the occupied
direct slots of b (`maskShift`). The direct slots then act on the
generators as exterior generators, as in Theorem 1 of
`notes/inprogress/macdonald_flow_polytope/one_vertex_resolution.md`, §1. The
condition compares lists of generators before alternating signs are
taken. It applies also to the lists obtained by adding identity pairs, that is,
direct summands A(−a) → A(−a) with identity differential, in
`notes/inprogress/macdonald_flow_polytope/stabilization.md`, §3. -/
def ExteriorLabels {F : FreeTerms} (L : Labelling μ ν lam F) : Prop :=
  ∃ base : Margins (growingColumns ν lam) → Multiset (ℕ × Weight),
    ∀ b ∈ fibres μ ν lam,
      (F.generators.filter fun g => (L g).val = b).val.map
        (fun g => (g.1, F.shift g.1 g.2)) =
      (base (through b)).map (fun p => p + maskShift ν lam b)

/-- The alternating character Σ_g (−1)^{i_g} q^{a_g} u^{d_g} of the generators g
assigned to fibre b, where i_g is the homological degree and (a_g, d_g)
the plane weight of g. -/
def fibreEuler {F : FreeTerms} (L : Labelling μ ν lam F)
    (b : Fibre (growingColumns ν lam) (μ.colLen 1)) : QQt :=
  ∑ g ∈ F.generators with (L g).val = b, F.signedMonomial macQ macT⁻¹ g

/-- The fibre identities for a labelling L and a family P: for every fibre b
of the triple, the fibre sum of b equals m_μ times the alternating
character of the generators assigned to b. For a labelled resolution,
summing these identities gives (4) for A and P (`AmbientIdentity`,
`ambientIdentity_of_resolution`). For R = 1 each fibre contains one flow,
by `fibre_injective_one`. For several positions a fibre can contain
several routings, whose weights may cancel. -/
def RealizesWeights {F : FreeTerms} (L : Labelling μ ν lam F)
    (P : YoungDiagram → SymFun QQt) : Prop :=
  ∀ b ∈ fibres μ ν lam, fibreSum P μ ν lam b = coneMonomial μ * fibreEuler L b

/-- If the fibre identities hold, each fibre sum is the value at (q, t⁻¹) of a
Laurent polynomial in two variables with integer coefficients, namely m_μ
times the signed sum of the monomials of the generators assigned to the
fibre. The weights of single flows lie in ℚ(q,t). -/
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

/-- Equation (4) of `notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`,
§1, for one presentation A and one family P: 𝒩_s(T) = m_μ · K_{𝒱_s}(TC_T),
with the K-polynomial computed in the coordinates of A and evaluated at
(q, t⁻¹). It is an identity of totals after evaluation. `RealizesWeights`
asks for one identity for each fibre of a labelled resolution. -/
def AmbientIdentity (A : Presentation μ ν lam) (P : YoungDiagram → SymFun QQt) : Prop :=
  clearedNumerator P μ ν lam = coneMonomial μ * A.coneK

/-- A graded free resolution of the quotient of A with a labelling that
satisfies the fibre identities gives `AmbientIdentity A P`. The
K-polynomial is the signed sum of the generator monomials
(`MacdonaldFlow.FreeTerms.Resolution.kEval_eq_sum`), and grouping the generators by fibre
gives the sum of the fibre sums. No Euler factor is inverted, so the
argument applies also when a direct slot has weight 1. -/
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

/-- If (4) holds for A and P (`AmbientIdentity`), then the lattice sum with
endpoint factor (`endpointSum`) equals E_s · m_μ · K_{𝒱_s}(TC_T). This
rewrite needs no hypothesis on P. For a Macdonald family, nonempty μ,
|μ| + |ν| = |λ| and ν ⊆ λ, `MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum`
identifies this lattice sum with the Macdonald coefficient G_T. -/
theorem AmbientIdentity.endpointSum_eq {A : Presentation μ ν lam}
    {P : YoungDiagram → SymFun QQt} (h : AmbientIdentity A P) :
    endpointSum P μ ν lam =
      endpointFactor ν lam (μ.colLen 1) * (coneMonomial μ * A.coneK) := by
  rw [endpointSum_eq_endpointFactor_mul, show clearedNumerator P μ ν lam = _ from h]

/-- The ambient theorem, (4) of `notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`,
§1: for every triple with nonempty inputs and Schur support there is a
graded presentation A of the union tangent cone in 𝒱_s such that (4) holds
for A and every family P of Macdonald functions (`AmbientIdentity`,
`SymFun.IsMacdonaldP` at (q, t)). The presentation is chosen
before P. `MacdonaldFlow.Cone.ambientSpaceTheorem_holds` in
`MacdonaldFlowAmbient` proves this statement, and
`MacdonaldFlow.Cone.threeEqualities_exists` proves (1), (3) and (4) together. -/
def AmbientSpaceTheorem : Prop :=
  ∀ μ ν lam : YoungDiagram, 0 < μ.size → 0 < ν.size → SchurSupported μ ν lam →
    ∃ A : Presentation μ ν lam, ∀ P : YoungDiagram → SymFun QQt,
      IsMacdonaldP macQ macT P → AmbientIdentity A P

/-- The flow resolution property of a triple: there are a graded
presentation A, graded free modules F with a graded free resolution of the
quotient of A, and a labelling L of the generators by fibres, such that L
satisfies `ExteriorLabels` and the fibre identities `RealizesWeights` hold
for every family P of Macdonald functions. One resolution and one
labelling serve every P. Minimality is not required. -/
def HasFlowResolution (μ ν lam : YoungDiagram) : Prop :=
  ∃ (A : Presentation μ ν lam) (F : FreeTerms) (L : Labelling μ ν lam F),
    Nonempty (FreeTerms.Resolution (addDeg ∘ A.weight) A.ideal F) ∧ ExteriorLabels L ∧
    ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P → RealizesWeights L P

/-- The flow resolution conjecture: every triple with nonempty inputs and
Schur support, including Littlewood–Richardson coefficients greater than
one, has the property `HasFlowResolution`. This statement extends the
resolution for the three corners
T = ((2,1),(2,1);(3,2,1)) in
`notes/inprogress/macdonald_flow_polytope/one_vertex_resolution.md`, §6.
Section 9 of that note specifies the grouping by fibres for several
positions. The written proof in
`notes/inprogress/macdonald_flow_polytope/stabilization.md`, §§3–5,
adds identity pairs and permits maps between different labels.
After `ambientSpaceTheorem_holds`, the Lean implication
`flowResolutionConjecture_of_freeDiagrams` still requires
`GradedResolutionTheorem` and `FreeDiagramFormula`. -/
def FlowResolutionConjecture : Prop :=
  ∀ μ ν lam : YoungDiagram, 0 < μ.size → 0 < ν.size → SchurSupported μ ν lam →
    HasFlowResolution μ ν lam

/-- The flow resolution conjecture implies the ambient theorem: sum the fibre
identities and apply `ambientIdentity_of_resolution`. This implication
uses no comparison with the Macdonald coefficient. The ambient theorem is also
proved without this hypothesis, as `ambientSpaceTheorem_holds`. -/
theorem ambientSpaceTheorem_of_flowResolutionConjecture
    (h : FlowResolutionConjecture) : AmbientSpaceTheorem := by
  intro μ ν lam hμ hν hs
  obtain ⟨A, F, L, ⟨D⟩, _, hw⟩ := h μ ν lam hμ hν hs
  exact ⟨A, fun P hP => ambientIdentity_of_resolution D (hw P hP)⟩

end Cone
end MacdonaldFlow
