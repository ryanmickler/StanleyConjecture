import StanleyConj.MacdonaldFlowCriterion

/-!
# From free lattice diagrams to a resolution of the union tangent cone

We separate the fixed-margin coefficient identity in the two kernel notes
from the geometric inputs. The comparison with the diagram formula is
posed before evaluating the nodes. It only involves the first input and
the number of columns. Neither the diagram formula nor existence of a
graded free resolution is assumed by the equivalence in
`MacdonaldFlow.Cone.flowResolutionConjecture_iff_integralFibres`.
-/

noncomputable section

open Finset SymFun UnionCorr Geo

namespace MacdonaldFlow.Cone

variable {n s : ℕ}

/-- All tables with the two given margins. Each entry is bounded by the
sink total. Labels in Lean are in source, sink, level order. -/
def marginTables (s : ℕ) (m : Margins n) :=
  let t := (∑ i, m.1 i).toNat
  (univ : Finset (Label n s → Fin (t+1))).filter fun r =>
    (∀ i, ∑ j, ∑ p, ((r (j,i,p)).val : ℤ) = m.1 i) ∧
    (∀ j, ∑ i, ∑ p, ((r (j,i,p)).val : ℤ) = m.2 j)

/-- Coefficient of the unbounded kernel in *Lattice diagrams for every
Macdonald triple*, `1a5ac5d:notes/bdd_lattice_diagrams.md`, §1, Theorem 1,
(1)–(2). For support S we sum the coefficients of all diagrams containing S.
The lattice characters are q and u = 1/t, so η = 1 − (qu)⁻¹. -/
def diagramCoefficient (a : Finset (Label n s) → TorusLaurent) (m : Margins n) :
    TorusLaurent :=
  ∑ r ∈ marginTables s m,
    let S := univ.filter fun e => 0 < (r e).val
    let B := ∑ D ∈ (univ : Finset (Label n s)).powerset with S ⊆ D, a D
    let level := ∑ e, e.2.2.val * (r e).val
    B * (1 - AddMonoidAlgebra.single (-1,-1) 1) ^ S.card *
      AddMonoidAlgebra.single (0, (level : ℤ)) 1

/-- The part of the free diagram identity used here. One family of integral
coefficients works simultaneously for all reachable through margins, before
physical specialization. This compares Theorem 1 in §1 of
`fd31fdf:notes/bdd_kernel_flows.md` with Theorem 1 in §1 of
`1a5ac5d:notes/bdd_lattice_diagrams.md` for the first-column input.
The two formulas are written results. Their comparison remains a hypothesis. -/
def FreeDiagramFormula : Prop :=
  ∀ μ : YoungDiagram, 0 < μ.size → ∀ n : ℕ,
    ∃ a : Finset (Label n (μ.colLen 1)) → TorusLaurent,
    ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
    ∀ m : Margins n,
      let G := routings n (μ.size - μ.length) (μ.colLen 1) m
      G.Nonempty → ∑ g ∈ G, signedWeight P μ g =
        (specializeTorusLaurent (diagramCoefficient a m) : QQt)

/-- Finite graded free resolutions for homogeneous quotients of polynomial
rings in finitely many variables. All variables have ordinary degree one.
No particular torus weights, ranks or labels are prescribed. -/
def GradedResolutionTheorem : Prop :=
  ∀ (n : ℕ) (w : Fin n → Weight), (∀ i, w i .deg = 1) →
    ∀ I : Ideal (MvPolynomial (Fin n) ℂ), IsHomogeneousIdeal w I →
      ∃ F, Nonempty (FreeTerms.Resolution w I F)

/-- Evaluate the two Laurent variables at q and t⁻¹. The range records
integrality of the coefficients as well as Laurent polynomiality. -/
def physicalLaurent : TorusLaurent →+* QQt :=
  MacCongruence.laurentQt.val.toRingHom.comp specializeTorusLaurent.toRingHom

/-- The sign from exterior degree and the two torus shifts are integral. -/
theorem character_mem_range (x : ℕ × Weight) : character x ∈ physicalLaurent.range := by
  unfold character
  rw [mul_assoc]
  refine mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
  refine ⟨AddMonoidAlgebra.single (x.2 .e1, x.2 .e2) 1, ?_⟩
  change (specializeTorusLaurent _ : QQt) = _
  simp [specializeTorusLaurent_single]

/-- Every physical node monomial is an integral Laurent polynomial. -/
theorem kernel_mem_range (ν lam : YoungDiagram) (m : Margins (growingColumns ν lam)) :
    kernel (Xnode ν lam) (Znode ν lam) m ∈ physicalLaurent.range := by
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

/-- Multiply the unbounded coefficient by the node monomial only after
summing the routings. No integrality is required of a single routing. -/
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
      kernel (Xnode ν lam) (Znode ν lam) (through b) := by
    rw [sum_mul]
    exact sum_congr rfl fun g hg => by rw [physicalSummand, (mem_filter.mp hg).2]
  rw [eq]
  refine mul_mem ?_ (kernel_mem_range _ _ _)
  by_cases hg : G.Nonempty
  · exact ⟨diagramCoefficient a (through b), (ha P hP _ hg).symm⟩
  · rw [not_nonempty_iff_eq_empty.mp hg, sum_empty]
    exact physicalLaurent.range.zero_mem

/-- In the presentation from the ambient theorem, the refined variables
have ordinary degree one, so the graded resolution theorem applies. -/
theorem AmbientSpaceTheorem.resolvedAmbient (ha : AmbientSpaceTheorem)
    (hr : GradedResolutionTheorem) {μ ν lam : YoungDiagram}
    (hm : 0 < μ.size) (hn : 0 < ν.size) (hs : Supported μ ν lam) :
    ResolvedAmbient μ ν lam := by
  obtain ⟨A, hA⟩ := ha μ ν lam hm hn hs
  obtain ⟨F, hF⟩ := hr _ (addDeg ∘ A.weight) (fun i => by simp [addDeg, A.plane])
    A.ideal A.homogeneous
  exact ⟨A, F, hF, hA⟩

/-- Combine the ambient identity, a graded resolution theorem and the
fixed-margin diagram expansion to produce a labelled resolution by
stabilization. `MacdonaldFlow.Cone.ambientSpaceTheorem_holds` supplies
the first input on Schur support with nonempty inputs. In this route
`GradedResolutionTheorem` and `FreeDiagramFormula` remain explicit
hypotheses. The equality of the total characters alone gives neither
the exterior profiles nor the fibre identities. -/
theorem flowResolutionConjecture_of_freeDiagrams (ha : AmbientSpaceTheorem)
    (hr : GradedResolutionTheorem) (hd : FreeDiagramFormula) :
    FlowResolutionConjecture := by
  intro μ ν lam hm hn hs
  exact hasFlowResolution_of_integralFibres (ha.resolvedAmbient hr hm hn hs)
    (hd.integralFibres hm ν lam)

/-- Under the graded resolution theorem and the diagram identity, requiring
the exterior labels adds no condition to the ambient theorem. -/
theorem flowResolutionConjecture_iff_ambientSpaceTheorem
    (hr : GradedResolutionTheorem) (hd : FreeDiagramFormula) :
    FlowResolutionConjecture ↔ AmbientSpaceTheorem :=
  ⟨ambientSpaceTheorem_of_flowResolutionConjecture,
    fun ha => flowResolutionConjecture_of_freeDiagrams ha hr hd⟩

end MacdonaldFlow.Cone
