import StanleyConj.GenKTTJumpAllocation
import StanleyConj.GenKTTJumpColumns

/-!
# Simultaneous flags for a list of terminal triples

This is the simultaneous choice of flags in `notes/geometric_ktt/horn_separation.md`, §5. Let `T`
be the row union of a list of triples with proportional selections. We interleave the row flags
chosen for the pieces to obtain row flags for `T`. They are fixed before any plane is given.

A plane is then replaced by one plane on each piece: intersect with the first summand, project to
the sum of the others, and repeat (`GenKTTJumpSplit`). Compare the rows selected by the given
plane with those selected by the planes on the pieces. The number of selected rows reaching a
column can only increase on the inputs and can only decrease on the output. The padded zero rows
of `T` belong to the empty triple at the end of the list.
-/

noncomputable section
namespace UnionCorr.KTT
open Module StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flags

variable {T X Y : Triple} {l : List Triple} {n w a b : ℕ}

/-- A triple with proportional selections has positive Schur coefficient, because its sizes match
and its monomial point lies on the union correspondence. -/
theorem Triple.proportionalSelections.positive (h : T.proportionalSelections) :
    0 < T.multiplicity := Horn.positive_of_onUnion h.2.1 h.2.2.1

/-- **Simultaneous choice of flags, §5.** Let `T` be the row union of the list `l` of triples with
proportional selections, fitting in the `n × w` rectangle. There is one triple `F` of row bases
such that every subspace `W`, of any dimension, gives a list `c` of cuts whose pieces are the
members of `l` in order. In every column, the selected input rows of the cuts are together at
least as many as those selected by `W`, and the selected output rows are at most as many. -/
theorem RowUnion.simultaneousFlags (h : RowUnion T l) (ht : SupportedBox T n w)
    (hp : ∀ U ∈ l, Triple.proportionalSelections U) :
    ∃ F : Frames (Fin n), Bases F ∧ ∀ W : Submodule ℂ (Fin n → ℂ),
      ∃ c : List FlagCut, c.map FlagCut.U = l ∧
        ∀ j, (selectedTriple T F W).1.colLen j ≤ (c.map fun p => p.B.1.colLen j).sum ∧
          (selectedTriple T F W).2.1.colLen j ≤ (c.map fun p => p.B.2.1.colLen j).sum ∧
          (c.map fun p => p.B.2.2.colLen j).sum ≤ (selectedTriple T F W).2.2.colLen j := by
  induction l generalizing T n with
  | nil =>
    refine ⟨fun _ => 1, fun _ => by simp, fun W => ⟨[],rfl,fun j => ?_⟩⟩
    obtain ⟨hm,hn,_⟩ := h
    simp [selectedTriple, fac1, colLen_subRows, hm j, hn j]
  | cons U l ih =>
    rw [List.forall_mem_cons] at hp
    obtain ⟨V,hV,hv⟩ := supported_list l fun B hb => (hp.2 B hb).positive
    have ht' : RowUnion T [U,V] := by
      simpa only [RowUnion, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, hV.1, hV.2.1, hV.2.2] using h
    obtain ⟨hu,hv',he⟩ := ht.remove ht' hp.1.positive hv
    obtain ⟨F,hF⟩ := hp.1.potentialFlag
    obtain ⟨G,hG,hc⟩ := ih hV hv' hp.2
    let D := ht'.flagSplit he hu.heights hv'.heights w
    refine ⟨D.join F G, D.join_bases hF.bases hG, fun W => ?_⟩
    obtain ⟨c,hec,hc'⟩ := hc (D.rightPlane W)
    let P : FlagCut := ⟨U,F,jumpRows F (D.leftPlane W),D.leftPlane W,_,hF,
      flagSelection_jumpRows F _ hF.bases,hp.1.1⟩
    refine ⟨P :: c, congrArg (List.cons U) hec, fun j => ?_⟩
    have hj := ht'.selectedTriple_colLen he hu.heights hv'.heights w F G W hF.bases hG j
    simp only [List.map_cons, List.sum_cons]
    exact ⟨hj.1.trans (Nat.add_le_add_left (hc' j).1 _),
      hj.2.1.trans (Nat.add_le_add_left (hc' j).2.1 _),
      (Nat.add_le_add_left (hc' j).2.2 _).trans hj.2.2⟩

end UnionCorr.KTT
