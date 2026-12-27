import StanleyConj.HookRibbonConnectedCorrespondence

/-!
# Lifting exchanges from paired words to single-side supports

GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*,
unpublished `bdd_circular_subwords.md` at `52e4bc7`, §5. The two entries
whose flags change can belong to different squares. Concatenate the words
and read each flag at its own colour and time to obtain an exchange of two
actual sites outside the prescribed set.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Words Finset

variable {p n : ℕ}

/-- A physical site is indexed by its square and its forward time. -/
def tag (z : LSite p) := (z.col, z.src.val + p*z.tgt.val)

/-- The index distinguishes any two physical sites. -/
theorem tag_injective : Function.Injective (tag (p := p)) := by
  intro x y h
  have hc := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  exact index_inj hc ht

/-- All available times in the first square, followed by all available times
in the second square. This list includes cells outside the two triangles. -/
def tags (P : Finset (LSite p)) :=
  ((times P false (p*p)).map fun t => (false,t)) ++
  ((times P true (p*p)).map fun t => (true,t))

/-- Read the contact at a tagged time. -/
def contact (S : Finset (LSite p)) (z : Bool × ℕ) : Bool := contactAt S z.1 z.2

/-- A physical tag records a contact precisely when the site is present. -/
@[simp] theorem contact_tag {S : Finset (LSite p)} {z : LSite p} :
    contact S (tag z) ↔ z ∈ S := by
  change contactAt S z.col (z.src.val + p*z.tgt.val) ↔ _
  rw [← mem_sites, sites_contactAt]

/-- Every unprescribed physical site occurs among the available times. -/
theorem mem_tags {P : Finset (LSite p)} {z : LSite p} (hz : z ∉ P) : tag z ∈ tags P := by
  have h : contactAt P z.col (z.src.val + p*z.tgt.val) = false :=
    Bool.eq_false_iff.mpr fun e => hz (contact_tag.mp e)
  cases c : z.col <;> simp [c] at h <;> simp [tags, tag, c, cell_bound z, h]

variable {P S T : Finset (LSite (n+1))}

/-- Concatenating the two flagged words amounts to recording the flags
of the tagged list. -/
theorem record_tags (P S : Finset (LSite (n+1))) :
    record (fun z => swapIndex n z.2) (contact S) (tags P) =
      (pair P (contactAt S)).1 ++ (pair P (contactAt S)).2 := by
  simp [record, contact, tags, pair, trace, List.map_map, Function.comp_def]

/-- The word encoding determines the support once the omitted contacts
are required in both sets. -/
theorem pair_inj (hs : P ⊆ S) (ht : P ⊆ T)
    (h : pair P (contactAt S) = pair P (contactAt T)) : S = T := by
  have e : record (fun z => swapIndex n z.2) (contact S) (tags P) =
      record (fun z => swapIndex n z.2) (contact T) (tags P) := by
    rw [record_tags, record_tags, h]
  ext z
  by_cases hz : z ∈ P
  · exact iff_of_true (hs hz) (ht hz)
  · have he := congrArg Prod.snd (List.map_inj_left.mp e _ (mem_tags hz))
    have eq : contact S (tag z) = contact T (tag z) := by simpa using he
    rw [← contact_tag, ← contact_tag (S := T), eq]

/-- Two physical sites removed by a single exchange must be the same site.
This applies across the boundary between the squares as well. -/
theorem removed_unique (ht : P ⊆ T)
    (h : PairExch (pair P (contactAt S)) (pair P (contactAt T)))
    {x y : LSite (n+1)} (hx : x ∈ S) (hx' : x ∉ T) (hy : y ∈ S) (hy' : y ∉ T) :
    x = y := by
  have e := h.append
  rw [← record_tags, ← record_tags] at e
  apply tag_injective
  exact lost_unique e (mem_tags (mt (@ht x) hx')) (mem_tags (mt (@ht y) hy'))
    (contact_tag.mpr hx) (Bool.eq_false_iff.mpr (mt contact_tag.mp hx'))
    (contact_tag.mpr hy) (Bool.eq_false_iff.mpr (mt contact_tag.mp hy'))

/-- A word exchange between equal-sized site sets gives actual ridge
adjacency, in the cardinality convention of `Circular.FacetAdj`. -/
theorem pair_exchange (hs : P ⊆ S) (hc : S.card = T.card)
    (h : PairExch (pair P (contactAt S)) (pair P (contactAt T))) :
    S ≠ T ∧ (S ∩ T).card + 1 = T.card := by
  have hn : S ≠ T := by
    rintro rfl
    have := h.append.lost
    rw [lost_self] at this
    contradiction
  have ex : ∃ x ∈ T, x ∉ S := by
    by_contra! sub
    exact hn (eq_of_subset_of_card_le (show T ⊆ S from fun _ => sub _) hc.le).symm
  obtain ⟨x, hx, hx'⟩ := ex
  have e : S ∩ T = T.erase x := by
    ext y
    rw [mem_inter, mem_erase]
    exact ⟨fun ⟨hy,hy'⟩ => ⟨fun he => hx' (he ▸ hy),hy'⟩,
      fun ⟨ne,hy⟩ => ⟨by_contra fun hy' => ne (removed_unique hs h.symm hy hy' hx hx'), hy⟩⟩
  exact ⟨hn, by rw [e, card_erase_add_one hx]⟩

end SymFun.HookRibbon.Circular.Connected
