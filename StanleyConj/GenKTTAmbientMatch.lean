import StanleyConj.GenKTTWeightMatch
import StanleyConj.GenKTTAmbientCharacter

/-!
# Matching ambient horizontal weights for a row union

Suppose some coordinates of the ambient space of a triple are already matched with coordinates of
its two children, with equal horizontal weights. This file extends the matching to all
coordinates. The horizontal weights of the parent and the children agree with multiplicities
(`GenKTTAmbientCharacter`), so the remaining coordinates can be paired within each horizontal
weight. This is the matching of linear equations in §6 of `notes/geometric_ktt/gktt_weights.md`.
-/

namespace UnionCorr.KTT

variable {T A B : Triple}

/-- Let the rows of `T` be the rows of `A` and `B` together, in each of the three diagrams.
Suppose the coordinates of `A`, `B` and `T` are divided into basis coordinates, indexed by `ι`,
`κ` and both together, and additional coordinates, indexed by `α`, `β` and `γ`. If the matched
basis coordinates have equal horizontal weights, there is a bijection of the full index sets
that fixes the basis coordinates and preserves horizontal weights. The second conclusion
expresses that basis coordinates are fixed: the bijection preserves any labels `x` and `y` of
them when all additional coordinates have one common label `z`. -/
theorem RowUnion.ambientMatch (h : RowUnion T [A,B]) (P : Ambient T) (Q : Ambient A)
    (R : Ambient B) {ι κ α β γ : Type}
    [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] [Fintype γ]
    (p : (ι ⊕ κ) ⊕ γ ≃ P.Coord) (q : ι ⊕ α ≃ Q.Coord) (r : κ ⊕ β ≃ R.Coord)
    (hx : ∀ i, P.weight (p (.inl (.inl i))) .e1 = Q.weight (q (.inl i)) .e1)
    (hy : ∀ j, P.weight (p (.inl (.inr j))) .e1 = R.weight (r (.inl j)) .e1) :
    ∃ e : (ι ⊕ α) ⊕ (κ ⊕ β) ≃ (ι ⊕ κ) ⊕ γ,
      (∀ i, P.weight (p (e i)) .e1 =
        Sum.elim (fun i => Q.weight (q i) .e1) (fun j => R.weight (r j) .e1) i) ∧
      (∀ (V : Type) (x : ι → V) (y : κ → V) (z : V) i,
        Sum.elim (Sum.elim x y) (fun _ => z) (e i) =
          Sum.elim (Sum.elim x (fun _ => z)) (Sum.elim y (fun _ => z)) i) := by
  let u := fun i => Q.weight (q (.inl i)) .e1
  let v := fun j => R.weight (r (.inl j)) .e1
  let a := fun i => Q.weight (q (.inr i)) .e1
  let b := fun j => R.weight (r (.inr j)) .e1
  let c := fun k => P.weight (p (.inr k)) .e1
  have hp : Sum.elim (Sum.elim u v) c = fun i => P.weight (p i) .e1 := by
    funext i
    rcases i with (i | j) | k
    · exact (hx i).symm
    · exact (hy j).symm
    · rfl
  have hq : Sum.elim u a = fun i => Q.weight (q i) .e1 := by
    funext i
    cases i <;> rfl
  have hr : Sum.elim v b = fun j => R.weight (r j) .e1 := by
    funext j
    cases j <;> rfl
  have hw := h.ambientHorizontal P Q R
  rw [← Multiset.map_univ_val_equiv p, ← Multiset.map_univ_val_equiv q,
    ← Multiset.map_univ_val_equiv r] at hw
  obtain ⟨e, he, hlabels⟩ := match_padding u v a b c (by
    rw [hp, hq, hr]
    simpa only [Multiset.map_map, Function.comp_def] using hw)
  rw [hp, hq, hr] at he
  exact ⟨e, he, hlabels⟩

end UnionCorr.KTT
