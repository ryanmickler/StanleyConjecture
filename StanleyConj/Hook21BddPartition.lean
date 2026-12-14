import StanleyConj.Hook21BddConeTotal

/-!
# The expansion of the physical path series

We prove the half-open summation of §6 of our `notes/hook_family/hook_family_nonnegativity.md`,
commit `2407701`, with the sign count of §5 as a separate input.
Each full minimizing support contributes its representative monomials
divided by the product of its geometric binomials. The comparison of
§3 identifies their sum with the physical path series.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice

open SymFun YoungDiagram Hook21Mac Finset
open scoped Classical

variable {μ lam : YoungDiagram} {m k : ℕ}

/-- A minimizing support with as many columns as the dimension of the
projected demand space. -/
abbrev Full (m : ℕ) := {F : Finset (Index (m+1)) //
  Subdivision.Cell (project (m+1)) (objective m) F ∧ F.card = 2 * (m+1)}

/-- Every cell receiving a point under generic displacement is full. -/
theorem Piece.full {b : Vertex (m+1) → ℚ} {F S : Finset (Index (m+1))}
    {p : Demands (m+2)} (hb : Subdivision.Generic (project (m+1)) b)
    (hf : Subdivision.Cell (project (m+1)) (objective m) F) (h : Piece b F S p) :
    F.card = 2 * (m+1) := by
  obtain ⟨_, hx, _⟩ := h
  obtain ⟨_, _, w, hw, he, _⟩ := hx.assigned
  rw [hb.card hf.independent hw he, Module.finrank_pi]
  simp [Vertex, two_mul]

variable (hd : (KTT.stripCols μ lam).card = m+2) {b : Vertex (m+1) → ℚ}

/-- Generic displacement assigns each point of the physical graph to
exactly one full cell, even on a common face. Every summand is zero off
the graph. This pointwise identity lets us sum all degrees without
subtracting contributions from intersections. -/
theorem graph_partition (hb : Subdivision.Generic (project (m+1)) b) :
    physicalGraph hd = fun p => ∑ F : Full m, portion hd b F.val ∅ p := by
  funext p
  by_cases h : Balanced p ∧ total p = target (interior m p)
  · obtain ⟨F, ⟨hf, hp⟩, hu⟩ := unique_piece b h.1 h.2
    let G : Full m := ⟨F, hf, hp.full hb hf⟩
    rw [sum_eq_single G]
    · simp [physicalGraph, weighted, graphArray, h.1, h.2, portion, G, hp, term, monomial]
    · intro H _ hne
      have ha : ¬Piece b H.val ∅ p := fun hn =>
        hne (Subtype.ext (hu H.val ⟨H.property.1, hn⟩))
      exact if_neg ha
    · simp
  · rw [sum_eq_zero (fun F _ => show portion hd b F.val ∅ p = 0 from
      if_neg (fun hp => h (Piece.graph F.property.1 hp)))]
    by_cases he : Balanced p
    · have hn : total p ≠ target (interior m p) := fun ht => h ⟨he, ht⟩
      simp [physicalGraph, weighted, graphArray, he, hn]
    · simp [physicalGraph, weighted, he]

/-- On an L-shaped triple, sum one geometric series per ray of each full
support, with one numerator per lattice representative. This gives the
path series as a rational function independently of the sign counts.
The sum over representatives allows cones of arbitrary lattice index. -/
theorem pathSeries_expansion (hL : LShaped μ lam k)
    (hb : Subdivision.Generic (project (m+1)) b) :
    pathSeries hd k = ∑ F : Full m, ∑ p ∈ representatives b F.val,
      term hd p / ∏ i ∈ F.val, (1 - (physicalLabel hd k i).character) := by
  symm
  apply physicalGraph_total hd hL
  rw [graph_partition hd hb]
  exact HasTotal.sum univ (fun F _ => portion_total hd b hL F.property.1)

/-- The sign of the additive weight is exactly the physical reversal
convention, including the replacement of the corner by the pivot. -/
theorem negative_iff (hn : (KTT.stripCols μ lam).card = m+1) (k : ℕ) (i : Index m) :
    (physicalLabel hn k i).negative = true ↔ weight i < 0 := by
  rcases i with ⟨i,j⟩ | i | i
  · simp only [physicalLabel, weight, squareLabel]
    split
    · simp; omega
    · split <;> simp <;> omega
  · simp [physicalLabel, evenLabel, weight]
  · simp [physicalLabel, oddLabel, weight]

/-- For a path with `m+2` active columns, each full minimizing support has
`m+1` negative labels among its `2(m+1)` labels. The parameter here is one
less than the `m` in §5 of `notes/hook_family/hook_family_nonnegativity.md` at `48dbb74`, since
`Full m` uses `Index (m+1)`. These are denominator labels, distinct from
the complementary linear factors counted in the Jack multidegree. -/
def SignCounts (m : ℕ) : Prop :=
  ∀ F : Full m, (F.val.filter fun i => weight i < 0).card = m+1

/-- Pairs of a full support and a half-open representative on it. -/
abbrev TermIndex (b : Vertex (m+1) → ℚ) := Σ F : Full m, ↥(representatives b F.val)

/-- With the balance lemma, the rational expansion supplies all data
of `ConeSum`, including the two integral numerator exponents. -/
theorem cone_of_signCounts (hL : LShaped μ lam k) (hc : SignCounts m) :
    Nonempty (ConeSum (m+1) (physicalLabel hd k) (pathSeries hd k)) := by
  obtain ⟨b, hb⟩ := Subdivision.exists_generic (project (m+1))
  have hx (j : TermIndex b) : Piece b j.1.val j.1.val j.2.val :=
    (mem_representatives b).mp j.2.property
  unfold Piece at hx
  choose x hcut hr using hx
  have he (j : TermIndex b) := lift_exponents hd hL (hcut j).assigned.1
    (hcut j).assigned.2.1 (hr j)
  refine ⟨{
    J := TermIndex b
    F := fun j => j.1.val
    full := fun j => j.1.property.2
    balance := ?_
    u := x
    bounds := fun j i _ => (hcut j).bounds i
    a := fun j => qExponent hd j.2.val + (interior m j.2.val).data.T
    b := fun j => tExponent hd j.2.val - (interior m j.2.val).data.T
    liftQ := fun j => (he j).1
    liftT := fun j => (he j).2
    identity := ?_
  }⟩
  · intro j
    simpa only [negative_iff hd k] using hc j.1
  · rw [pathSeries_expansion hd hL hb, Fintype.sum_sigma]
    apply sum_congr rfl
    intro F _
    rw [← sum_attach]
    apply sum_congr rfl
    intro p _
    rw [term, monomial_eq]
    rfl

end UnionCorr.Zeta.HookFan.Lattice
