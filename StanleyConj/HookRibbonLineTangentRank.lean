import StanleyConj.HookRibbonLineVariation
import StanleyConj.HookRibbonDistanceBalance
import StanleyConj.HookRibbonMatchedDeterminant
import StanleyConj.HookRibbonInitialMinor

/-!
# The rank condition on a triangular tangent

On either triangular line, each colour of a largest support gives a
matching minor of the full rank allowed for that colour. Adjoin an
unused column and row. Linearizing the vanishing of this larger minor
gives the second condition in `Matching.TangentEquations`. The argument
uses the reduced circular ideal only through its rank minors, as in
*Exact prefix and circular counts*, §5 (unpublished `prefix_count.md` at
`6ea539c`).
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours

open Geo Finset MvPolynomial

variable {p a b : ℕ} {S : Finset (LSite p)} {pos : Bool}

/-- The arrows from a given local colour can be indexed so that
the corresponding submatrix is diagonal, of the required size.
The order of the indices along an individual list is immaterial. -/
theorem matched_indices (S : Finset (LSite p)) (c : Bool) {n : ℕ}
    (h : LineFace a b S) (hn : chainLenFrom S c 0 = n) :
    ∃ r s : Fin n → Fin p, ∀ i j, (vertexPos c (s j),vertexPos (!c) (r i)) ∈ label S ↔ i = j := by
  cases c
  · let e := Fintype.equivFinOfCardEq (show Fintype.card ↥(upperA S) = n by
      rw [Fintype.card_coe,card_upperA_of_lineFace h,hn])
    refine ⟨fun i => (e.symm i).val.2, fun j => (e.symm j).val.1, fun i j => ?_⟩
    constructor
    · intro hij
      have hm : ((e.symm j).val.1,(e.symm i).val.2) ∈ upperA S :=
        mem_filter.mpr ⟨mem_univ _,hij⟩
      apply e.symm.injective
      exact Subtype.ext (((upperA_injective S).2 (e.symm i).property hm rfl).trans
        ((upperA_injective S).1 hm (e.symm j).property rfl))
    · rintro rfl
      exact (mem_filter.mp (e.symm i).property).2
  · let e := Fintype.equivFinOfCardEq (show Fintype.card ↥(lowerA S) = n by
      rw [Fintype.card_coe,card_lowerA_of_lineFace h,hn])
    refine ⟨fun i => (e.symm i).val.2.rev, fun j => (e.symm j).val.1.rev, fun i j => ?_⟩
    constructor
    · intro hij
      have hm : ((e.symm j).val.1,(e.symm i).val.2) ∈ lowerA S :=
        mem_filter.mpr ⟨mem_univ _,hij⟩
      apply e.symm.injective
      exact Subtype.ext (((lowerA_injective S).2 (e.symm i).property hm rfl).trans
        ((lowerA_injective S).1 hm (e.symm j).property rfl))
    · rintro rfl
      exact (mem_filter.mp (e.symm i).property).2

/-- The support on one of the two local lines is of largest size
with the two prescribed ranks in their local order. -/
def FullLine (a b : ℕ) (pos : Bool) (S : Finset (LSite (a+b+1))) : Prop :=
  S ∈ supports (a+b+1) (lineRank a b pos false) (lineRank a b pos true)

variable {U : Finset (LSite (a+b+1))}

/-- Both local ranks are attained, also on the reflected line. -/
theorem FullLine.attained (h : FullLine a b pos U) (c : Bool) :
    chainLenFrom U c 0 = lineRank a b pos c := by
  have hp : a+b+1 = lineRank a b pos false + lineRank a b pos true + 1 := by
    cases pos <;> simp [lineRank, add_comm]
  have he := support_equality hp h
  cases c
  · exact he.1
  · exact he.2.1

/-- An evaluation and a derivation at the evaluation on the full
matrix ring. The evaluation is a scalar matching and the derivation
is the rightward part of the variation. Annihilation of every
equation of the reduced circular complex is required. -/
structure LineTangent (a b : ℕ) (pos : Bool) (U : Finset (LSite (a+b+1)))
    (v : NCoord (a+b+1) → ℂ) where
  weight : ℂ
  nonzero : weight ≠ 0
  point : MvPolynomial (NCoord (a+b+1)) ℂ →+* ℂ
  tangent : MvPolynomial (NCoord (a+b+1)) ℂ →+ ℂ
  leibniz : ∀ x y, tangent (x*y) = point x * tangent y + point y * tangent x
  entry : ∀ c i j, point (X (lineEntry pos c i j)) =
    if (vertexPos c i,vertexPos (!c) j) ∈ label U then weight else 0
  change : ∀ c i j, tangent (X (lineEntry pos c i j)) =
    lineVariation pos v (vertexPos c i) (vertexPos (!c) j)
  relations : ∀ z ∈ Zideal a b, tangent z = 0

variable {v : NCoord (a+b+1) → ℂ}

/-- The linearized rank bound at a matching, in matrix indices.
Both the source column and the target row of this colour are unused. -/
theorem LineTangent.rank_entry (D : LineTangent a b pos U v) (h : FullLine a b pos U)
    (c : Bool) (i j : Fin (a+b+1))
    (hi : ¬ ∃ d, (vertexPos c i,d) ∈ label U)
    (hj : ¬ ∃ k, (k,vertexPos (!c) j) ∈ label U) :
    lineVariation pos v (vertexPos c i) (vertexPos (!c) j) = 0 := by
  obtain ⟨r,s,he⟩ := matched_indices U c (mem_filter.mp h).2 (h.attained c)
  rw [← D.change]
  let M := Matrix.of fun y x => (X (lineEntry pos c x y) : MvPolynomial (NCoord (a+b+1)) ℂ)
  refine unmatched_entry_vanishes D.point D.tangent D.leibniz M r s ?_ ?_ j i ?_ ?_
  · intro k l
    simp only [M,Matrix.of_apply,D.entry,he]
    by_cases hk : k = l <;> simp [hk,D.nonzero]
  · intro r' s'
    exact D.relations _ (rankMinor_mem pos c s' r' (Nat.lt_succ_self _))
  · intro k
    simp only [M,Matrix.of_apply,D.entry,ite_eq_right (fun e => hj ⟨_,e⟩)]
  · intro k
    simp only [M,Matrix.of_apply,D.entry,ite_eq_right (fun e => hi ⟨_,e⟩)]

/-- Any physical entry with distinct endpoint colours has a pair
of matrix indices on the chosen line. Its source determines the
colour of the matrix. -/
theorem opposite_indices {s t : ℕ} (hs : s < 2*p) (ht : t < 2*p) (hc : s%2 ≠ t%2) :
    ∃ c : Bool, ∃ i j : Fin p, s = vertexPos c i ∧ t = vertexPos (!c) j := by
  obtain ⟨c,i,rfl⟩ := exists_vertexPos hs
  obtain ⟨d,j,rfl⟩ := exists_vertexPos ht
  rw [vertexPos_mod,vertexPos_mod] at hc
  have he : d = !c := by cases c <;> cases d <;> simp_all
  exact ⟨c,i,j,rfl,by rw [he]⟩

/-- At a full matching the linearized rank equations vanish in
every entry from an unused source to an unused target. -/
theorem LineTangent.rank (D : LineTangent a b pos U v) (h : FullLine a b pos U)
    (s t : ℕ) (hi : ¬ ∃ d, (s,d) ∈ label U) (hj : ¬ ∃ k, (k,t) ∈ label U) :
    lineVariation pos v s t = 0 := by
  by_cases hv : s < t ∧ t < 2*(a+b+1) ∧ s%2 ≠ t%2
  · obtain ⟨c,i,j,rfl,rfl⟩ := opposite_indices (hv.1.trans hv.2.1) hv.2.1 hv.2.2
    exact D.rank_entry h c i j hi hj
  · rw [lineVariation,dite_eq_right hv]

end SymFun.HookRibbon.Circular.Tours
