import StanleyConj.HookRibbonConnectedDiagram
import StanleyConj.HookRibbonConnectedGridTests

/-!
# Two common orders for a specified partition

Sufficiency of Lemma 6 and Theorem 1 in GPT Astra 6.3, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, §4, with the two zero positions of
`residual_tour.md` at `2253b1a`, §4, Lemma 5. We count the two halves
directly and use the common orders of `HookRibbonLiftOrders`.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular Circular.Tours Equiv

variable {p a : ℕ} {x f : ℕ → ℕ} {E : Perm ℕ} {P : Finset (LSite p)}

/-- The declared circle matching gives every physical assignment. -/
theorem Diagram.physical (h : Diagram p a f E) : ReadsPhysical p E f := by
  intro i hi
  have e := h.read (p+i) ⟨by omega,by omega⟩
  rwa [show p+i+1-p = i+1 by omega] at e

/-- Among the physical inputs, exactly a have X as their opening.
The others contribute to the Y half. -/
theorem Diagram.physical_sum (h : Diagram p a (previous (range (p+1)) x) E)
    (cnt : count x (range (p+1)) = a+1) :
    (∑ i ∈ range p, (incoming p a E (p+i)).toNat) + a = p := by
  have e : physicalScore p a E false 0 p = a := by
    rw [h.physical.score,min_self]
    have m := count_starts (p := p) (fun _ hi => previous_spec x hi)
    omega
  let sc := fun i => arcScore false (2*(0+1)+Bool.toNat false)
    (2*(p+1)+(!false).toNat) (Xcoord p i) (Ycoord p (E i))
  have zeros : ∑ i ∈ range p, sc i = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    simp [sc,arcScore,Xcoord]
    omega
  have ex : (∑ i ∈ range (2*p), sc i) = a := (physicalScore_sum p a E false 0 p).symm.trans e
  rw [two_mul,sum_range_add,zeros,zero_add] at ex
  conv_lhs => rhs; rw [← ex]
  rw [← sum_add_distrib]
  have one : (∑ _i ∈ range p, (1 : ℕ)) = p := by simp
  refine Eq.trans ?_ one
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [incoming_line (show onLine p a (p+i) from ⟨by omega,by omega⟩)]
  by_cases l : Ycoord p (E (p+i)) < Xcoord p (p+i)
  · rw [decide_eq_true l,Bool.toNat_true]
    simp [sc,arcScore,l.not_gt]
  · rw [decide_eq_false l,Bool.toNat_false]
    simp only [sc,arcScore,Xcoord,Ycoord,Bool.false_eq_true,ite_false,Bool.not_false,
      Bool.toNat_true,Bool.toNat_false]
    unfold Xcoord Ycoord at l
    split <;> omega

/-- Exactly a blank inputs contribute to the Y half. The extra
blank X₀ begins at the first endpoint and contributes zero. -/
theorem blank_incoming (E : Perm ℕ) {i : ℕ} (hi : i < p) :
    (incoming p a E i).toNat = if i < a then 1 else 0 := by
  by_cases ne : i = a
  · subst i
    simp [incoming,Xcoord,Ycoord,show a+1-p = 0 by omega]
  · by_cases h : i < a <;> simp [incoming,hi,ne,h]

/-- Both parts of the joined list have size p. -/
theorem Diagram.block_sizes (h : Diagram p a (previous (range (p+1)) x) E)
    (cnt : count x (range (p+1)) = a+1) (le : a ≤ p) (c : Bool) :
    (blockInputs p a E c).card = p := by
  have tot : (∑ i ∈ range (2*p), (incoming p a E i).toNat) = p := by
    rw [two_mul,sum_range_add]
    have first : (∑ i ∈ range p, (incoming p a E i).toNat) = a := by
      have eq : (range p).filter (fun i => i < a) = range a := by ext i; simp; omega
      calc
        _ = ∑ i ∈ range p, if i < a then 1 else 0 :=
          sum_congr rfl (fun _ hi => blank_incoming E (mem_range.mp hi))
        _ = a := by simp [eq]
    rw [first,add_comm]
    exact h.physical_sum cnt
  have size : (blockInputs p a E true).card = p := by
    have eq (i : ℕ) : (incoming p a E i).toNat =
        if incoming p a E i = true then 1 else 0 := by cases incoming p a E i <;> rfl
    simp_rw [eq] at tot
    simpa [blockInputs] using tot
  cases c
  · have all := card_filter_add_card_filter_not (s := range (2*p))
      (fun i => incoming p a E i = true)
    simp only [Bool.not_eq_true,card_range] at all
    unfold blockInputs at *
    omega
  · exact size

/-- The sum of incoming colours over the nonfixed paths is p-a.
The only possible blank among them is X₀. -/
theorem Diagram.extended_sum (h : Diagram p a (previous (range (p+1)) x) E)
    (cnt : count x (range (p+1)) = a+1) :
    (∑ i ∈ extendedInputs p a, (incoming p a E i).toNat) + a = p := by
  have sub : Ico p (2*p) ⊆ extendedInputs p a := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Ico.mp hi
    exact mem_extendedInputs.mpr ⟨r,by omega⟩
  have e := sum_subset (f := fun i => (incoming p a E i).toNat) sub (by
    intro i hi n
    have m := mem_extendedInputs.mp hi
    rw [mem_Ico] at n
    unfold onLine at m
    rw [blank_incoming E (by omega),ite_eq_right (by omega)])
  have shift := sum_Ico_add' (fun i => (incoming p a E i).toNat) 0 p p
  simp only [zero_add,Nat.Ico_zero_eq_range] at shift
  rw [← e,show 2*p = p+p by omega,← shift]
  simpa only [add_comm] using h.physical_sum cnt

/-- **Shortest realization over P.** The grid inequalities on the blocks
provide two independent common orders. Their reduced words retain P
and have exactly the stated contact count. -/
theorem Diagram.realize (h : Diagram p a (previous (range (p+1)) x) E)
    (cnt : count x (range (p+1)) = a+1) (le : a ≤ p) (tests : Tests a P x) :
    ∃ R, P ⊆ R ∧ OrderedEnds p a (pos (R.disjSum R) false) ∧ exitPos R = E ∧
      ∃ σ τ, CutOrders p a E σ τ ∧ ShortCut p E σ ∧
        R.card + inversions σ (2*p) + inversions τ (2*p) = 2*(p*p) := by
  have bound := (h.physical.iff_tests cnt).mpr tests
  choose w hw using fun c => bound.target_order h.outside h.fixed (h.block_sizes cnt le c)
  obtain ⟨σ,τ,cut,short,l,r⟩ := cutLists_of_orders hw h.outside h.fixed
  obtain ⟨R,sub,ord,eq,size⟩ :=
    cut.realize l r (cut.first_order short) (cut.second_order short)
  exact ⟨R,sub,ord,eq,σ,τ,cut,short,size⟩

end SymFun.HookRibbon.Circle
