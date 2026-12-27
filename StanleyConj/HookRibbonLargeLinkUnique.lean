import StanleyConj.HookRibbonLargeLinkTable
import StanleyConj.HookRibbonLargeLinkGraph

/-!
# Uniqueness on the active disk

The connected case of GPT Astra 6.3, *Integral mixed differences for every
hook by a shelling of the circular complex*, `mixed_hook_tours.md` at
`6a9e64d`, Theorem 7, §6, "Restricting to the interacting arcs" and
"The local calculation on one disk". The same data occur in *A Boolean
interval partition of the residual circular complex*, `residual_tour.md`
at `8709e14`, §5 (unpublished).

We assume the representation by a canonical word on the active arcs,
with a common planar exterior return and cut. Only the forward direction
of the representation is needed to rule out two positive pairs.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Disk

variable {n h root : ℕ} {w r : List ℕ} {o q : Repair}

/-- A completion of the canonical word with the actual permutation of
outputs, the prescribed half size and one orbit through all inputs.
The indices of the omissions are in increasing order. -/
structure Completion (n h : ℕ) (w r : List ℕ) (root : ℕ) (o : Repair) : Prop where
  ordered : o.sites.1 < o.sites.2
  bound : o.sites.2 < (canonical h w).first.length + (canonical h w).second.length
  result : repair n h (canonical h w) o.sites = some o
  perm : o.pairing.Perm (List.range n)
  halves : (canonical h o.pairing).size = (canonical h w).size
  tour : ∀ i < n, i ∈ orbit o.pairing r root n

/-- Each ordered pair of names at the contacts appears in order on the
orbit starting at the given cut. -/
def Positive (n : ℕ) (r : List ℕ) (root : ℕ) (o : Repair) : Prop :=
  ∀ x y, (x,y) ∈ o.contacts →
    (orbit o.pairing r root n).idxOf x < (orbit o.pairing r root n).idxOf y

/-- The local word test gives a planar target two letters shorter. -/
theorem Completion.target (ho : Completion n h w r root o) :
    planar h o.pairing = true ∧
    (canonical h o.pairing).first.length + (canonical h o.pairing).second.length + 2 =
      (canonical h w).first.length + (canonical h w).second.length := by
  have he := ho.result
  unfold repair at he
  dsimp only at he
  split at he
  · rename_i ok
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    have ep := congrArg Repair.pairing (Option.some.inj he)
    rw [← ep]
    exact ⟨ok.1.2, ok.2⟩
  · contradiction

/-- The preliminary length filter keeps every input admitting a completion.
The planar length identity is checked on all permutations of this size. -/
theorem Completion.input (ho : Completion n h w r root o)
    (hw : w.Perm (List.range n)) (hs : unseparated h w = true)
    (hv : verified n h = true) : w ∈ inputs n h := by
  obtain ⟨hp, hl⟩ := ho.target
  have lengths : checkLengths n h = true := (Bool.and_eq_true_iff.mp hv).1
  have hk := List.all_eq_true.mp lengths o.pairing (List.mem_permutations'.mpr ho.perm)
  simp only [hp, Bool.not_true, Bool.false_or, beq_iff_eq] at hk
  have hw' : w.length = n := hw.length_eq.trans List.length_range
  refine List.mem_filter.mpr ⟨List.mem_permutations'.mpr hw, ?_⟩
  simp only [candidate, hs, Bool.true_and, beq_iff_eq, hw', ← ho.halves, ← hk]
  exact hl.symm

/-- Every positive completion occurs in the list counted by the kernel. -/
theorem Completion.mem (ho : Completion n h w r root o) (hp : Positive n r root o) :
    o ∈ (options n h w).filter (wins n r root) := by
  refine List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨o.sites, ?_, ho.result⟩, ?_⟩
  · exact List.mem_flatMap.mpr ⟨_, List.mem_range.mpr ho.bound,
      List.mem_map.mpr ⟨_, List.mem_range.mpr ho.ordered, rfl⟩⟩
  · exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun i hi =>
      List.contains_iff_mem.mpr (ho.tour i (List.mem_range.mp hi)),
      List.all_eq_true.mpr fun (x,y) hx => decide_eq_true (hp x y hx)⟩

/-- Any two positive completions are identical for four to six active
chords satisfying the separation tests and any planar exterior return.
No cycle property or lower bound on the number of completions is required. -/
theorem unique (lo : 4 ≤ n) (hi : n ≤ 6) (hh : h ≤ 1)
    (hw : w.Perm (List.range n)) (hs : unseparated h w = true)
    (hr : r.Perm (List.range n)) (hp : planar (1-h) r = true) (hc : root < n)
    (ho : Completion n h w r root o) (hq : Completion n h w r root q)
    (po : Positive n r root o) (pq : Positive n r root q) : o = q := by
  have hv := verified_of_bounds lo hi hh
  have checked : (inputs n h).all (checkWord n h) = true := (Bool.and_eq_true_iff.mp hv).2
  have cw := List.all_eq_true.mp checked w (ho.input hw hs hv)
  have mem : r ∈ returns n h := List.mem_filter.mpr ⟨List.mem_permutations'.mpr hr, hp⟩
  have size : ((options n h w).filter (wins n r root)).length ≤ 1 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cw r mem) root
      (List.mem_range.mpr hc))
  have mo := ho.mem po
  have mq := hq.mem pq
  generalize (options n h w).filter (wins n r root) = l at size mo mq
  match l with
  | [] => simp at mo
  | [a] => exact (List.mem_singleton.mp mo).trans (List.mem_singleton.mp mq).symm
  | _ :: _ :: _ => simp at size


/-- The active arcs are numbered by the X inputs of the shortened word.
Each edge interleaves, and every nonconstant two-colouring has an edge
between the two colours. -/
structure ConnectedDiagram (n h : ℕ) (w : List ℕ) (G : SimpleGraph ℕ) : Prop where
  perm : w.Perm (List.range n)
  interlace : ∀ i < n, ∀ j < n, G.Adj i j → crosses h w i j = true
  cut : ∀ c : ℕ → Bool, ∀ a < n, ∀ b < n, c a ≠ c b →
    ∃ i < n, ∃ j < n, c i ≠ c j ∧ G.Adj i j

/-- No active chord is isolated. In size six, apply connectivity to each
of the three cuts used to discard disconnected words. -/
theorem ConnectedDiagram.unseparated {G : SimpleGraph ℕ}
    (hw : ConnectedDiagram n h w G) (hn : TwoNeighbours G (Finset.range n)) :
    Disk.unseparated h w = true := by
  have len := hw.perm.length_eq.trans List.length_range
  simp only [Disk.unseparated, len, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, List.any_eq_true, Bool.or_eq_true, bne_iff_ne]
  constructor
  · intro i hi
    obtain ⟨j, hj, _, _, _, e, _⟩ := hn i (Finset.mem_range.mpr hi)
    exact ⟨j, Finset.mem_range.mp hj, hw.interlace i hi j (Finset.mem_range.mp hj) e⟩
  · by_cases e : n = 6
    · right
      intro k hk
      obtain ⟨i, hi, j, hj, hne, adj⟩ := hw.cut (fun i => decide (k ≤ i ∧ i < k+3))
        k (by omega) (k+3) (by omega) (by simp)
      exact ⟨i, hi, j, hj, hne, hw.interlace i hi j hj adj⟩
    · exact Or.inl e

/-- Two changes on a connected active diagram suffice for uniqueness
on the canonical word, with arbitrary original grid size. -/
theorem unique_of_changes {G : SimpleGraph ℕ} {s t C D : Finset ℕ}
    (hh : h ≤ 1) (hw : ConnectedDiagram n h w G)
    (hn : TwoNeighbours G (Finset.range n))
    (hs : Change G (Finset.range n) s C) (ht : Change G (Finset.range n) t D)
    (ne : s ≠ t) (hr : r.Perm (List.range n)) (hp : planar (1-h) r = true)
    (hc : root < n) (ho : Completion n h w r root o) (hq : Completion n h w r root q)
    (po : Positive n r root o) (pq : Positive n r root q) : o = q := by
  have bounds := active_card hn hs ht ne
  rw [Finset.card_range] at bounds
  exact unique bounds.1 bounds.2 hh hw.perm (hw.unseparated hn) hr hp hc ho hq po pq

end SymFun.HookRibbon.Circular.Tours.LargeLink.Disk
