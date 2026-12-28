import StanleyConj.TangentSpaceProof

/-!
# Matching the additional coordinates by horizontal weight

In §6 of `notes/geometric_ktt/gktt_weights.md` the ambient coordinates of the parent and of the
two children consist of matched basis coordinates and additional ones, which are linear equations
of the cones. This file matches the additional coordinates. If the total multisets of horizontal
weights agree, cancelling the weights of the matched coordinates shows that the multisets of the
additional weights agree. The additional coordinates can then be paired within each horizontal
weight. Only the existence of such a matching is proved.
-/

namespace UnionCorr.KTT

/-- Equal multisets of integer weights give a bijection preserving the
weight of each index, by matching the finite fibers separately. -/
private theorem match_weight_fibers {α β : Type} [Fintype α] [Fintype β]
    (f : α → ℤ) (g : β → ℤ) (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : α ≃ β, ∀ i, g (e i) = f i := by
  have hc (k : ℤ) : Fintype.card {i // f i = k} = Fintype.card {j // g j = k} := by
    simpa only [Multiset.count_map, Fintype.card_subtype, Finset.card, Finset.filter_val,
      @eq_comm ℤ k] using congrArg (Multiset.count k) h
  let e := fun k => Fintype.equivOfCardEq (hc k)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

/-- Let `r` and `s` be the weights of two families of basis coordinates. Let `a` and `b` be the
weights of the additional coordinates of the two children, and `c` those of the parent. Suppose
the multiset of all the weights `r`, `s`, `c` is the sum of the multiset of `r`, `a` and that
of `s`, `b`. Then there is a bijection between the two index sets that fixes the basis
coordinates and preserves weights. The second conclusion expresses that basis coordinates are
fixed: the bijection preserves any labels `x` and `y` of the basis coordinates when all
additional coordinates have one common label `z`. -/
theorem match_padding {ι κ α β γ : Type}
    [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] [Fintype γ]
    (r : ι → ℤ) (s : κ → ℤ) (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ)
    (h : Finset.univ.val.map (Sum.elim (Sum.elim r s) c) =
      Finset.univ.val.map (Sum.elim r a) + Finset.univ.val.map (Sum.elim s b)) :
    ∃ e : (ι ⊕ α) ⊕ (κ ⊕ β) ≃ (ι ⊕ κ) ⊕ γ,
      (∀ i, Sum.elim (Sum.elim r s) c (e i) = Sum.elim (Sum.elim r a) (Sum.elim s b) i) ∧
      (∀ (V : Type) (x : ι → V) (y : κ → V) (z : V) i,
        Sum.elim (Sum.elim x y) (fun _ => z) (e i) =
          Sum.elim (Sum.elim x (fun _ => z)) (Sum.elim y (fun _ => z)) i) := by
  have hp : Finset.univ.val.map (Sum.elim a b) = Finset.univ.val.map c := by
    simp only [TSProof.univ_val_map_sumElim] at h ⊢
    rw [add_add_add_comm] at h
    exact (add_left_cancel h).symm
  obtain ⟨e, he⟩ := match_weight_fibers (Sum.elim a b) c hp
  refine ⟨(Equiv.sumSumSumComm ι α κ β).trans (Equiv.sumCongr (Equiv.refl _) e), ?_, ?_⟩
  · rintro ((i | i) | (j | j))
    · rfl
    · exact he (.inl i)
    · rfl
    · exact he (.inr j)
  · rintro V x y z ((i | i) | (j | j)) <;> rfl

end UnionCorr.KTT
