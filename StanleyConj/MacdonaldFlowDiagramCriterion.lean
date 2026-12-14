import StanleyConj.MacdonaldFlowCriterion

/-!
# From the free diagram formula to the flow resolution conjecture

This module deduces the flow resolution conjecture
(`MacdonaldFlow.Cone.FlowResolutionConjecture`) from three statements
(`MacdonaldFlow.Cone.flowResolutionConjecture_of_freeDiagrams`):

* `MacdonaldFlow.Cone.AmbientSpaceTheorem`, proved in Lean as
  `MacdonaldFlow.Cone.ambientSpaceTheorem_holds`, whose only transitive admissions
  are the two cited theorems of Haiman used for Claim K;
* `MacdonaldFlow.Cone.GradedResolutionTheorem`, an explicit hypothesis: every
  homogeneous quotient of a polynomial ring over ℂ in finitely many variables of
  ordinary degree one has a finite graded free resolution. This is Hilbert's
  syzygy theorem for graded modules. The note cited below gives the standard
  proof. Lean does not prove it here;
* `MacdonaldFlow.Cone.FreeDiagramFormula`, an explicit hypothesis: for each first
  input μ and each n, one family of integral diagram coefficients gives the sum
  of the signed weights of the routings at every margin that has a routing. It
  compares two written theorems, cited below.

The written argument in `notes/inprogress/macdonald_flow_polytope/stabilization.md`,
§§3–5, supplies the latter two inputs and uses identity pairs, that is,
direct summands A(−a) → A(−a) with identity differential, to realize the labels.
Both inputs remain explicit hypotheses in Lean. Neither is admitted.

## Notation

* n is the number of sources and of sinks. For a triple T = (μ, ν; λ) it is the
  number of columns of λ that meet λ/ν. Put s := μ′₂. A direct label (j, i, p)
  consists of a source j, a sink i and a level p < s. A lattice diagram is a set
  of direct labels.
* u := t⁻¹, β := qu = q/t and η := 1 − β⁻¹.
* For margins m = (r, c), a margin table (`MacdonaldFlow.Cone.marginTables`) is a
  table θ of nonnegative integers on the direct labels whose sink totals are r
  and whose source totals are c. Its support S(θ) is the set of labels with
  θ > 0.
* For coefficients a_D indexed by lattice diagrams D, put b_S := Σ_{D ⊇ S} a_D.
  The diagram coefficient (`MacdonaldFlow.Cone.diagramCoefficient`) at margins m
  is Σ_θ b_{S(θ)} η^{|S(θ)|} u^{Σ p θ_{jip}}, summed over the margin tables θ.
* The physical specialization (`MacdonaldFlow.Cone.physicalLaurent`) sends an
  integral Laurent polynomial in q and u to ℚ(q, t) by q ↦ q and u ↦ t⁻¹. Its
  range is the ring of integral Laurent polynomials in q and t.

## Main results

* `MacdonaldFlow.Cone.FreeDiagramFormula.integralFibres`: the free diagram
  formula implies the integral fibre condition
  (`MacdonaldFlow.Cone.IntegralFibres`) for every triple with μ nonempty.
* `MacdonaldFlow.Cone.AmbientSpaceTheorem.resolvedAmbient`: the ambient space
  theorem and the graded resolution theorem imply the resolved ambient condition
  for every triple with nonempty inputs and Schur support.
* `MacdonaldFlow.Cone.flowResolutionConjecture_of_freeDiagrams`.
* `MacdonaldFlow.Cone.flowResolutionConjecture_iff_ambientSpaceTheorem`: under
  the graded resolution theorem and the free diagram formula, the flow resolution
  conjecture is equivalent to the ambient space theorem.

## Sources

* `notes/inprogress/macdonald_flow_polytope/stabilization.md`, §4, "Integral
  fibres from the free diagram formula", and §5, "Geometric inputs and Lean
  status".
* The note `bdd_lattice_diagrams.md`, *Lattice diagrams for every Macdonald
  triple*, §1, "The kernel and the three forms", Theorem 1, (1)–(2), on the
  unpushed branch `codex/bdd-circular-lattice` (commit `1a5ac5d`). A written
  proof: the unbounded kernel weight at margins (r, c) is the sum (2) over
  margin tables.
* The note `bdd_kernel_flows.md`, *Flow polytopes for arbitrary inputs and a
  positive formula for two shifts*, §1, "The fixed-margin polytope", Theorem 1,
  on the unpushed branch `codex/bdd-circular-lattice` (commit `fd31fdf`). A
  written proof: the sum of the edge and block weights over the integral flows
  at fixed margins is the corresponding coefficient of the kernel.
-/

noncomputable section

open Finset SymFun UnionCorr Geo

namespace MacdonaldFlow.Cone

variable {n s : ℕ}

/-- The margin tables of m = (r, c): the tables θ of nonnegative integers on the
direct labels (j, i, p) whose totals at each sink i are r_i and whose totals at
each source j are c_j. The entries are restricted to 0, …, Σ_i r_i, which makes the set
finite. The restriction excludes no table, since each entry is at most its sink total. -/
def marginTables (s : ℕ) (m : Margins n) :=
  let t := (∑ i, m.1 i).toNat
  (univ : Finset (Label n s → Fin (t+1))).filter fun r =>
    (∀ i, ∑ j, ∑ p, ((r (j,i,p)).val : ℤ) = m.1 i) ∧
    (∀ j, ∑ i, ∑ p, ((r (j,i,p)).val : ℤ) = m.2 j)

/-- The diagram coefficient at margins m for coefficients a_D indexed by lattice
diagrams D: the sum over margin tables θ of m of
b_{S(θ)} η^{|S(θ)|} u^{Σ p θ_{jip}}, where S(θ) is the support of θ,
b_S := Σ_{D ⊇ S} a_D and η := 1 − (qu)⁻¹. This is the unbounded kernel weight (2)
of Theorem 1 in §1 of the note `bdd_lattice_diagrams.md` on the unpushed branch
`codex/bdd-circular-lattice` (commit `1a5ac5d`). -/
def diagramCoefficient (a : Finset (Label n s) → TorusLaurent) (m : Margins n) :
    TorusLaurent :=
  ∑ r ∈ marginTables s m,
    let S := univ.filter fun e => 0 < (r e).val
    let B := ∑ D ∈ (univ : Finset (Label n s)).powerset with S ⊆ D, a D
    let level := ∑ e, e.2.2.val * (r e).val
    B * (1 - AddMonoidAlgebra.single (-1,-1) 1) ^ S.card *
      AddMonoidAlgebra.single (0, (level : ℤ)) 1

/-- The free diagram formula: for every nonempty μ and every n there are integral
Laurent coefficients a_D, indexed by the lattice diagrams D for n and s = μ′₂,
such that for every Macdonald family P and all margins m with at least one
routing, the sum of the signed weights W_μ(g) over the routings g with margins
m is the specialization of the diagram coefficient at m. The node monomials are
not included. This is an explicit hypothesis. It compares Theorem 1 in §1 of
the note `bdd_kernel_flows.md` (commit `fd31fdf`) with Theorem 1 in §1 of the
note `bdd_lattice_diagrams.md` (commit `1a5ac5d`), both on the unpushed branch
`codex/bdd-circular-lattice`, for the first-column input of μ. The two theorems
have written proofs. Their comparison is the written argument of
`notes/inprogress/macdonald_flow_polytope/stabilization.md`, §4. -/
def FreeDiagramFormula : Prop :=
  ∀ μ : YoungDiagram, 0 < μ.size → ∀ n : ℕ,
    ∃ a : Finset (Label n (μ.colLen 1)) → TorusLaurent,
    ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
    ∀ m : Margins n,
      let G := routings n (μ.size - μ.length) (μ.colLen 1) m
      G.Nonempty → ∑ g ∈ G, signedWeight P μ g =
        (specializeTorusLaurent (diagramCoefficient a m) : QQt)

/-- The graded resolution theorem: for every finite set of variables with weights
of ordinary degree one and every ideal I of ℂ[z_1, …, z_n] that is homogeneous
for these weights, the quotient ℂ[z_1, …, z_n]/I has a finite graded free
resolution. The torus parts of the weights are arbitrary. This is an explicit
hypothesis. It is Hilbert's syzygy theorem for graded modules, whose standard
proof is written out in `notes/inprogress/macdonald_flow_polytope/stabilization.md`,
§5. -/
def GradedResolutionTheorem : Prop :=
  ∀ (n : ℕ) (w : Fin n → Weight), (∀ i, w i .deg = 1) →
    ∀ I : Ideal (MvPolynomial (Fin n) ℂ), IsHomogeneousIdeal w I →
      ∃ F, Nonempty (FreeTerms.Resolution w I F)

/-- The ring homomorphism from integral Laurent polynomials in two variables to
ℚ(q, t) that sends the monomial with exponents (a, b) to q^a t^{−b}. Its range is
the ring of Laurent polynomials in q and t with integer coefficients. -/
def physicalLaurent : TorusLaurent →+* QQt :=
  MacCongruence.laurentQt.val.toRingHom.comp specializeTorusLaurent.toRingHom

/-- For a homological degree i and a weight with plane exponents (a, b), the character
(−1)^i q^a u^b lies in the range of the physical specialization
(`MacdonaldFlow.Cone.physicalLaurent`). -/
theorem character_mem_range (x : ℕ × Weight) : character x ∈ physicalLaurent.range := by
  unfold character
  rw [mul_assoc]
  refine mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
  refine ⟨AddMonoidAlgebra.single (x.2 .e1, x.2 .e2) 1, ?_⟩
  change (specializeTorusLaurent _ : QQt) = _
  simp [specializeTorusLaurent_single]

/-- For all margins m = (r, c), the node monomial Z^r X^c at the source and sink nodes X_j and
Z_i of the triple (`MacdonaldFlow.Xnode`, `MacdonaldFlow.Znode`) lies in the range of the
physical specialization (`MacdonaldFlow.Cone.physicalLaurent`). Each node is a monomial in q and
t. -/
theorem marginMonomial_mem_range (ν lam : YoungDiagram) (m : Margins (growingColumns ν lam)) :
    marginMonomial (Xnode ν lam) (Znode ν lam) m ∈ physicalLaurent.range := by
  refine mul_mem (Subring.prod_mem _ fun i _ => pow_mem ?_ _)
    (Subring.prod_mem _ fun j _ => pow_mem ?_ _)
  · refine ⟨AddMonoidAlgebra.single (↑(column ν lam i + 1 : ℕ),
      ↑(ν.colLen (column ν lam i) + 1 : ℕ)) 1, ?_⟩
    change (specializeTorusLaurent _ : QQt) = _
    simp only [specializeTorusLaurent_single, Znode, div_eq_mul_inv, zpow_neg, zpow_natCast]
  · refine ⟨AddMonoidAlgebra.single (-↑(column ν lam j),
      -↑(lam.colLen (column ν lam j))) 1, ?_⟩
    change (specializeTorusLaurent _ : QQt) = _
    simp [specializeTorusLaurent_single, Xnode, div_eq_mul_inv, mul_comm]

/-- The free diagram formula implies the integral fibre condition for every triple
with μ nonempty. The fibre sum of a fibre b is the routing sum at its through
margins times the character of its direct mask
(`MacdonaldFlow.Cone.fibreSum_eq_routingSum`). The routing sum is the sum of the
signed weights, which the formula makes integral, times the node monomial. No
single routing needs an integral weight. -/
theorem FreeDiagramFormula.integralFibres (hd : FreeDiagramFormula)
    {μ : YoungDiagram} (hm : 0 < μ.size) (ν lam : YoungDiagram) :
    IntegralFibres μ ν lam := by
  obtain ⟨a, ha⟩ := hd μ hm (growingColumns ν lam)
  intro P hP b hb
  change fibreSum P μ ν lam b ∈ physicalLaurent.range
  rw [fibreSum_eq_routingSum P hb]
  refine mul_mem ?_ (character_mem_range _)
  let G := routings (growingColumns ν lam) (μ.size - μ.length) (μ.colLen 1) (through b)
  have eq : routingSum P μ ν lam (through b) = (∑ g ∈ G, signedWeight P μ g) *
      marginMonomial (Xnode ν lam) (Znode ν lam) (through b) := by
    rw [sum_mul]
    exact sum_congr rfl fun g hg => by rw [physicalSummand, (mem_filter.mp hg).2]
  rw [eq]
  refine mul_mem ?_ (marginMonomial_mem_range _ _ _)
  by_cases hg : G.Nonempty
  · exact ⟨diagramCoefficient a (through b), (ha P hP _ hg).symm⟩
  · rw [not_nonempty_iff_eq_empty.mp hg, sum_empty]
    exact physicalLaurent.range.zero_mem

/-- The ambient space theorem and the graded resolution theorem imply the resolved
ambient condition for every triple with nonempty inputs and Schur support. The
variables of the presentation given by the ambient space theorem have ordinary
degree one, so the graded resolution theorem applies to its ideal. -/
theorem AmbientSpaceTheorem.resolvedAmbient (ha : AmbientSpaceTheorem)
    (hr : GradedResolutionTheorem) {μ ν lam : YoungDiagram}
    (hm : 0 < μ.size) (hn : 0 < ν.size) (hs : SchurSupported μ ν lam) :
    ResolvedAmbient μ ν lam := by
  obtain ⟨A, hA⟩ := ha μ ν lam hm hn hs
  obtain ⟨F, hF⟩ := hr _ (addDeg ∘ A.weight) (fun i => by simp [addDeg, A.plane])
    A.ideal A.homogeneous
  exact ⟨A, F, hF, hA⟩

/-- The ambient space theorem, the graded resolution theorem and the free diagram
formula imply the flow resolution conjecture. The first two give the resolved
ambient condition and the third gives the integral fibre condition, and
`MacdonaldFlow.Cone.hasFlowResolution_of_integralFibres` constructs the labelled
resolution. `MacdonaldFlow.Cone.ambientSpaceTheorem_holds` proves the first
statement, so the conjecture follows from the explicit hypotheses
`MacdonaldFlow.Cone.GradedResolutionTheorem` and
`MacdonaldFlow.Cone.FreeDiagramFormula`. -/
theorem flowResolutionConjecture_of_freeDiagrams (ha : AmbientSpaceTheorem)
    (hr : GradedResolutionTheorem) (hd : FreeDiagramFormula) :
    FlowResolutionConjecture := by
  intro μ ν lam hm hn hs
  exact hasFlowResolution_of_integralFibres (ha.resolvedAmbient hr hm hn hs)
    (hd.integralFibres hm ν lam)

/-- Under the graded resolution theorem and the free diagram formula, the flow
resolution conjecture holds if and only if the ambient space theorem holds. The
forward implication uses neither hypothesis
(`MacdonaldFlow.Cone.ambientSpaceTheorem_of_flowResolutionConjecture`). -/
theorem flowResolutionConjecture_iff_ambientSpaceTheorem
    (hr : GradedResolutionTheorem) (hd : FreeDiagramFormula) :
    FlowResolutionConjecture ↔ AmbientSpaceTheorem :=
  ⟨ambientSpaceTheorem_of_flowResolutionConjecture,
    fun ha => flowResolutionConjecture_of_freeDiagrams ha hr hd⟩

end MacdonaldFlow.Cone
