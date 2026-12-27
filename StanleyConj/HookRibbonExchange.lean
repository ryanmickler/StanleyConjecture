import StanleyConj.HookRibbonExchangeTests

/-!
# Rank exchange on a shortest cyclic dependence

For §§4–5 of *A common complement from two rank tests*, unpublished
`common_complement.md` at `91c3699`. We prove the rank statements,
including the nonvanishing exchange, without using a linear
representation. The sole use of the cyclic basis test is in
`ShortDependence.exchange_basis`.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A B I K : Finset ℕ} {R : Finset ℕ → ℕ} {j i k : ℕ}

/-- **Basis exchange of §4.** Every basis containing K remains a basis
after replacing i by j. The positroid test turns the previously proved
cyclic bounds into full rank. -/
theorem ShortDependence.exchange_basis (h : ShortDependence A R j i K)
    (r : Positroid A k R) (kb : K ⊆ B) (ba : B ⊆ A)
    (ind : R B = B.card) (size : B.card = k) :
    R (insert j (B.erase i)) = k := by
  have sub := insert_subset h.step.left ((erase_subset i B).trans ba)
  refine le_antisymm ((r.mono sub).trans_eq r.full) ?_
  exact r.test _ sub ((h.exchange_card r.unit kb ind).trans size)
    (h.exchange_tests r.toRank r.unit kb ind (size.trans r.full.symm))

/-- The coefficient at i in the shortest dependence is nonzero in
any representation. Its rank formulation says that j can replace i
in the independent tail K. -/
theorem ShortDependence.exchange (h : ShortDependence A R j i K) (r : Positroid A k R) :
    R (insert j (K.erase i)) = K.card := by
  obtain ⟨B,kb,ba,ind,sz⟩ := r.toRank.extend_basis r.unit h.cyclic.1 h.indep
  have size := sz.trans r.full
  have eq := h.exchange_basis r kb ba ind size
  have swap := h.exchange_card r.unit kb ind
  have small := r.unit.indep_subset r.empty (eq.trans (swap.trans size).symm)
    (insert_subset_insert j (erase_subset_erase i kb))
  exact small.trans (h.exchange_card r.unit (Subset.refl _) h.indep)

/-- In any superset I of K, replacing i by j preserves rank. The two
exchanged tails span each other inside the original dependence. -/
theorem ShortDependence.replace_of_subset (h : ShortDependence A R j i K)
    (r : Positroid A k R) (sub : K ⊆ I) : R (insert j (I.erase i)) = R I := by
  have back : R (insert i (insert j (K.erase i))) = R (insert j (K.erase i)) := by
    rw [insert_comm,insert_erase h.first,h.span,h.exchange r]
  have e := r.toRank.span_mono (insert_subset_insert j (erase_subset_erase i sub)) back
  rw [insert_comm,insert_erase (sub h.first)] at e
  exact e.symm.trans (r.toRank.span_mono sub (h.span.trans h.indep.symm))

/-- For any cyclic interval starting at i, replacing i by its
predecessor j preserves rank. A proper prefix of K even remains
independent with both points present. -/
theorem ShortDependence.replace_interval (h : ShortDependence A R j i K)
    (r : Positroid A k R) (c : Cyclic A I) (hi : i ∈ I) (hj : j ∉ I) :
    R (insert j (I.erase i)) = R I := by
  by_cases sub : K ⊆ I
  · exact h.replace_of_subset r sub
  have ind : R (insert j I) = (insert j I).card :=
    (h.proper_prefix c hi hj sub).trans (card_insert_of_notMem hj).symm
  rw [r.unit.indep_subset r.empty ind (insert_subset_insert j (erase_subset i I)),
    r.unit.indep_subset r.empty ind (subset_insert j I),
    card_insert_of_notMem (fun e => hj (mem_erase.mp e).2),card_erase_add_one hi]

/-- **Shortest interval and key exchange, §§4–5.** For a nonempty
loopless positroid without coloops or consecutive parallels, there
are consecutive j,i and a cyclic tail K satisfying the required ranks.
Use `ShortDependence.nested` and `ShortDependence.proper_prefix` for
the two interval comparisons. The pair and deletion intervals are
cyclic by `Consecutive.pair` and `cyclic_erase`. -/
theorem Positroid.exists_short_exchange (r : Positroid A k R) (ha : A.Nonempty)
    (loopless : ∀ x ∈ A, 0 < R {x}) (noColoop : ∀ x ∈ A, R (A.erase x) = k)
    (pairs : ∀ ⦃j i⦄, Consecutive A j i → R {j,i} = 2) :
    ∃ j i K, ShortDependence A R j i K ∧ R (insert j (K.erase i)) = K.card := by
  obtain ⟨j,i,K,h⟩ := r.toRank.exists_short_dependence r.unit r.empty ha loopless
    (fun x hx => (noColoop x hx).trans r.full.symm) pairs
  exact ⟨j,i,K,h,h.exchange r⟩

end SymFun.HookRibbon.Circle
