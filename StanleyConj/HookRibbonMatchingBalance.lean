import StanleyConj.HookRibbonMatchingArrows
import StanleyConj.HookRibbonMatchingMinors

/-!
# Equality of the two arrow counts along a closed traversal

We apply the block rank argument of *Exact prefix and circular counts*, §5
(unpublished `prefix_count.md` at `6ea539c`) with the physical coordinates
of `arcAt`. A nonzero matching minor for every submatching is required on
each line. A later geometric step must produce these minors over a field in
which the entries from outside the traversal to its rows vanish.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p a b : ℕ} {S T : Finset (LSite p)}

/-- On the first line an arc at `(i,j)` gives an `A`-arrow precisely
when `i+j < p`. Its physical row is `j.rev`. -/
theorem mem_upperA_iff_arc {i j r : Fin p} (h : arcAt p (label S) i.val j.val) :
    (i,r) ∈ upperA S ↔ i.val+j.val < p ∧ r = j.rev := by
  have eq : 2*p-1-2*j.val = 2*j.rev.val+1 := by rw [Fin.val_rev]; omega
  unfold arcAt at h
  rw [eq] at h
  simp only [upperA, mem_filter, mem_univ, true_and]
  constructor
  · intro e
    have hlt := ((label_matching S).arc _ e).1
    rcases h with h | h
    · have hp := List.inj_on_of_nodup_map (label_matching S).starts e h rfl
      simp only [Prod.mk.injEq] at hp
      simp only at hlt
      exact ⟨by omega, Fin.ext (by omega)⟩
    · have ht := ((label_matching S).arc _ e).2.2.2.1
      have hf := ((label_matching S).arc _ h).2.2.2.2
      simp only at ht hf
      rw [ht] at hf
      contradiction
  · rintro ⟨hlt,rfl⟩
    rcases h with h | h
    · exact h
    · have := ((label_matching S).arc _ h).1
      simp only at this
      omega

/-- On the second line the two colour classes exchange roles. The
reflected arc gives an `A`-arrow exactly when `p ≤ j+i`. -/
theorem mem_lowerA_iff_arc {i j r : Fin p} (h : arcAt p (label T) j.val i.val) :
    (i,r) ∈ lowerA T ↔ p ≤ j.val+i.val ∧ r = j.rev := by
  have eq : 2*p-1-2*i.val = 2*i.rev.val+1 := by rw [Fin.val_rev]; omega
  unfold arcAt at h
  rw [eq] at h
  simp only [lowerA, mem_filter, mem_univ, true_and]
  constructor
  · intro e
    have hlt := ((label_matching T).arc _ e).1
    rcases h with h | h
    · have ht := ((label_matching T).arc _ e).2.2.2.1
      have hf := ((label_matching T).arc _ h).2.2.2.2
      simp only at ht hf
      rw [ht] at hf
      contradiction
    · have hp := List.inj_on_of_nodup_map (label_matching T).starts e h rfl
      simp only [Prod.mk.injEq] at hp
      simp only at hlt
      have hr : r.rev = j := Fin.ext (by omega)
      exact ⟨by omega, by rw [← hr, Fin.rev_rev]⟩
  · rintro ⟨hlt,rfl⟩
    rw [Fin.rev_rev]
    rcases h with h | h
    · have := ((label_matching T).arc _ h).1
      simp only at this
      omega
    · exact h

/-- Count the arrows above a list of columns by a permutation of
those columns. The row of each allowed entry is prescribed. -/
private theorem count_arrows {C : Finset (Fin p)} (E : Finset (Fin p × Fin p))
    (σ : Equiv.Perm (↥C)) (r : ↥C → Fin p) (P : ↥C → Prop) [DecidablePred P]
    (h : ∀ i j, ((σ i).val,j) ∈ E ↔ P i ∧ j = r i) :
    (univ.filter P).card = (E.filter (fun e => e.1 ∈ C)).card := by
  apply card_bij (fun i _ => ((σ i).val,r i))
  · intro i hi
    exact mem_filter.mpr ⟨(h _ _).mpr ⟨(mem_filter.mp hi).2, rfl⟩,(σ i).property⟩
  · intro i _ j _ he
    exact σ.injective (Subtype.ext (congrArg Prod.fst he))
  · rintro ⟨c,y⟩ he
    obtain ⟨he,hc⟩ := mem_filter.mp he
    obtain ⟨i,hi⟩ := σ.surjective (⟨c,hc⟩ : ↥C)
    obtain ⟨hp,rfl⟩ := (h i y).mp (by rw [hi]; exact he)
    exact ⟨i, mem_filter.mpr ⟨mem_univ _,hp⟩, by rw [hi]⟩

/-- **Equality of the two counts on a closed traversal.** The
opposite matchings must have full size. The matrix over `K` has
rank at most `a` and all indicated subminors must be nonzero.
The zero block uses the rows of the traversal and the columns
outside it. Repeated edges and disconnected traversals are allowed. -/
theorem balance_of_matching_minors {K : Type*} [Field K] {M : Matrix (Fin p) (Fin p) K}
    (hp : p = a+b+1) (hs : S ∈ supports p a b) (ht : T ∈ supports p b a)
    (C : Finset (Fin p)) (J : ↥C → Fin p) (σ : Equiv.Perm (↥C))
    (top : ∀ i : ↥C, arcAt p (label S) i.val.val (J i).val)
    (bot : ∀ i : ↥C, arcAt p (label T) (J i).val (σ i).val.val)
    (hr : M.rank ≤ a) (hu : MatchingMinors M (upperA S)) (hl : MatchingMinors M (lowerA T))
    (h0 : ∀ i, ∀ c ∉ C, M (J i).rev c = 0) :
    (univ.filter fun i : ↥C => i.val.val + (J i).val < p).card =
      (univ.filter fun i : ↥C => p ≤ (J i).val + (σ i).val.val).card := by
  obtain ⟨he,hf⟩ := matchingA_card hp hs ht
  rw [count_arrows (upperA S) (Equiv.refl (↥C)) (fun i => (J i).rev)
    (fun i => i.val.val + (J i).val < p) (fun i _ => mem_upperA_iff_arc (top i)),
    count_arrows (lowerA T) σ (fun i => (J i).rev)
    (fun i => p ≤ (J i).val + (σ i).val.val) (fun i _ => mem_lowerA_iff_arc (bot i))]
  apply hu.balance hl hr he hf
  · rintro ⟨x,y⟩ he hx
    have hr := ((mem_upperA_iff_arc (r := y) (top ⟨x,hx⟩)).mp he).2
    change ∀ c ∉ C, M y c = 0
    rw [hr]
    exact h0 _
  · rintro ⟨x,y⟩ he hx
    obtain ⟨i,hi⟩ := σ.surjective (⟨x,hx⟩ : ↥C)
    have hr := ((mem_lowerA_iff_arc (r := y) (bot i)).mp (by rw [hi]; exact he)).2
    change ∀ c ∉ C, M y c = 0
    rw [hr]
    exact h0 _

end SymFun.HookRibbon.Circular.Tours
