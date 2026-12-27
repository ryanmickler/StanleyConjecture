import StanleyConj.HookRibbonToursPairing

/-!
# The ordinary facet tour is a single circuit

We prove the grid and slot circuit assertion in §3 of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the circular
complex*, unpublished `mixed_hook_tours.md` at `6a9e64d`. The proof
combines the fixed blank exits with the stack arc calculation. Every
physical-to-physical path comes from a stack arc because one end exits
on the right and hence is marked. The opposite end is then unique.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p a b i j : ℕ} {S : Finset (LSite p)} {c : Bool}

/-- A marked source paired by the grids has the indicated stack arc.
Every marked position opens an arc, so uniqueness in the opposite
permutation suffices. -/
theorem label_of_mark_general (h : S ∈ supports p a b)
    (hi : i < p) (mark : p ≤ exits S c (p+i))
    (meet : exits S c (p+i) + exits S (!c) (p+j) + 1 = 2*p) :
    (2*i+c.toNat,2*j+(!c).toNat) ∈ label S := by
  have m := (marked_iff_right S c hi).mpr mark
  obtain ⟨⟨x,y⟩,arc,hx⟩ := List.mem_map.mp ((marked_iff_start (mem_filter.mp h).2 _).mp m)
  change x = 2*i+c.toNat at hx
  subst x
  obtain ⟨d,u,v,_,_,e,rfl,eq⟩ := joined_of_label_general h arc
  have same : c = d ∧ i = u := by cases c <;> cases d <;> simp at e ⊢ <;> omega
  obtain ⟨rfl,rfl⟩ := same
  have e' : p+v = p+j := (exits S (!c)).injective (by omega)
  rwa [show j = v by omega]

/-- For ordinary supports the partner of a marked source closes its stack arc. -/
theorem label_of_mark (hp : p = a+b+1) (h : S ∈ supports p a b)
    (hi : i < p) (mark : p ≤ exits S c (p+i))
    (meet : exits S c (p+i) + exits S (!c) (p+j) + 1 = 2*p) :
    (2*i+c.toNat,2*j+(!c).toNat) ∈ label S := by
  subst p
  exact label_of_mark_general h hi mark meet

/-- **Both directions of the physical path test** for supports of the prescribed size.
The indices are the source indices on the respective forward grids. -/
theorem physical_pair_iff_general (h : S ∈ supports p a b)
    (hi : i < p) (hj : j < p) :
    exits S false (p+i) + exits S true (p+j) + 1 = 2*p ↔
      (2*i,2*j+1) ∈ label S ∨ (2*j+1,2*i) ∈ label S := by
  constructor
  · intro meet
    by_cases ge : p ≤ exits S false (p+i)
    · exact .inl (label_of_mark_general h hi ge (j := j) meet)
    · have g : p ≤ exits S true (p+j) := by omega
      exact .inr (label_of_mark_general h hj g (j := i)
        (by rw [Nat.add_comm (exits S true _)]; exact meet))
  · rintro (arc | arc)
    · obtain ⟨d,u,v,_,_,x,y,eq⟩ := joined_of_label_general h arc
      have same : d = false ∧ u = i ∧ v = j := by cases d <;> simp at x y ⊢ <;> omega
      obtain ⟨rfl,rfl,rfl⟩ := same
      exact eq
    · obtain ⟨d,u,v,_,_,x,y,eq⟩ := joined_of_label_general h arc
      have same : d = true ∧ u = j ∧ v = i := by cases d <;> simp at x y ⊢ <;> omega
      obtain ⟨rfl,rfl,rfl⟩ := same
      rw [Nat.add_comm (exits S false _)]
      exact eq

/-- Physical paths meet exactly on the stack arcs of an ordinary support. -/
theorem physical_pair_iff (hp : p = a+b+1) (h : S ∈ supports p a b)
    (hi : i < p) (hj : j < p) :
    exits S false (p+i) + exits S true (p+j) + 1 = 2*p ↔
      (2*i,2*j+1) ∈ label S ∨ (2*j+1,2*i) ∈ label S := by
  subst p
  exact physical_pair_iff_general h hi hj

/-- The physical exits of the joined word agree exactly with the
stack matching, with the second grid's position indexing reversed. -/
theorem exitPos_iff_arcAt_general (h : S ∈ supports p a b)
    (hi : i < p) (hj : j < p) :
    exitPos S (p+i) = j ↔ arcAt p (label S) i j := by
  have fw := (support_equality_general h).2.2.1
  have e := join_iff S (show p+i < 2*p by omega) (2*p-1-j)
  rw [fw,fw,show 2*p-1-j = p+(p-1-j) by omega,
    physical_pair_iff_general h hi (show p-1-j < p by omega)] at e
  unfold exitPos arcAt
  rw [show 2*p-1-2*j = 2*(p-1-j)+1 by omega,← e]
  omega

/-- For ordinary supports the physical output test agrees with the label. -/
theorem exitPos_iff_arcAt (hp : p = a+b+1) (h : S ∈ supports p a b)
    (hi : i < p) (hj : j < p) :
    exitPos S (p+i) = j ↔ arcAt p (label S) i j := by
  subst p
  exact exitPos_iff_arcAt_general h hi hj

/-- **The single-line exit theorem for every rank bound.** A support
of size `p.choose 2 + a` has first rank `a`, and its two attained ranks
sum to at least `p-1`. This suffices for the fixed blank and physical
arc assertions, independently of the relation between `p` and `a+b`. -/
theorem lineExits_general (p a b : ℕ) : LineExits p a b := by
  intro S h
  refine ⟨fun i hi ne => fixed_blank_exits_general h hi ne,?_⟩
  intro i hi hj
  exact (exitPos_iff_arcAt_general h hi hj).mp rfl

/-- **Residual single-line exits** at `p = a+b`, including the case
where the second attained rank falls short of its bound by one. -/
theorem lineExits_residual (a b : ℕ) : LineExits (a+b) a b :=
  lineExits_general _ _ _

/-- **The fixed blank and physical exit assertions for every ordinary
rank pair.** There are no reducedness or chain hypotheses beyond the
definition of `supports`. -/
theorem lineExits_holds (hp : p = a+b+1) : LineExits p a b := by
  subst p
  exact lineExits_general _ _ _

/-- **The ordinary facet circuit assertion**, for all ranks including
the zero-rank cases. Every starting slot is visited exactly once before
the tour returns to its initial blank. -/
theorem facetCircuits_holds (a b : ℕ) : FacetCircuits a b :=
  facetCircuits_of_lineExits (lineExits_holds rfl) (lineExits_holds (by omega))

/-- Every ordinary facet gives a complete traversal of both input
positions at every site, in the sense of the tour machine. -/
theorem complete_of_facet {F : Finset (Site (a+b+1))} (hf : F ∈ circularFacets a b) :
    (grid a b).Complete F :=
  complete_of_slotCircuit (facetCircuits_holds a b F hf)

end SymFun.HookRibbon.Circular.Tours
