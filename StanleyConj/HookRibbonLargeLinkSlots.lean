import StanleyConj.HookRibbonLargeLinkLines
import StanleyConj.HookRibbonLargeLinkReturn
import StanleyConj.HookRibbonToursRidgeSlots

/-!
# The six switched slots of a split link

GPT Astra 6.3, *Integral mixed differences for every hook by a shelling
of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`, Theorem 7,
§6, "Two disks", and *A Boolean interval partition of the residual
circular complex*, `residual_tour.md` at `559f43b`, §§3 and 5 (unpublished).
The two directed triangles identify six distinct inputs in the original
word. In every completion the slot permutation is the original slot
permutation precomposed with one transposition on each triple.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {p : ℕ} {X : Finset (Finset (Site p))} {T F : Finset (Site p)}
  {B : Triangles X T} {d : Bool → ℕ → Bool × ℕ} {σ : Perm (Slot p)}

/-- Name a slot by the outgoing edge of its directed triangle. The
name of the site is also the name of its earlier input. -/
structure Names (B : Triangles X T) where
  site : Hexagon.Input → Site p
  mem : ∀ u, site u ∈ vertices X T
  mark : ∀ u, B.mark (site u) = u
  slot : Hexagon.Input → Slot p
  tail : ∀ u, readSlot (slot u) = (u.1,entry T (site u) false)

/-- All six names can be chosen once and for all above the given face. -/
theorem Triangles.names (B : Triangles X T)
    (onto : ∀ u, ∃ x ∈ vertices X T, B.mark x = u) : Nonempty (Names B) := by
  choose x hx mx using onto
  choose w hw using fun u : Hexagon.Input => exists_read u.1 (entry_bound T (x u) false)
  exact ⟨⟨x,hx,mx,w,hw⟩⟩

namespace Names

variable (N : Names B)

/-- Each named comparison lies on its indicated line. -/
theorem side_site (u : Hexagon.Input) : side (N.site u) = u.1 := by
  rw [← B.line, N.mark]

/-- An omitted comparison on the link is outside the original face. -/
theorem outside (u : Hexagon.Input) : N.site u ∉ T := by
  obtain ⟨_,_,h⟩ := mem_biUnion.mp (N.mem u)
  exact (mem_sdiff.mp h).2

/-- The next name on a line reads the later input of the current switch. -/
theorem head (s : Bool) (i : Fin 3) :
    readSlot (N.slot (s,Hexagon.next i)) = (s,entry T (N.site (s,i)) true) := by
  rw [N.tail, B.next _ (N.mem (s,i)) _ (N.mem (s,Hexagon.next i))
    (by rw [N.side_site, N.side_site]) (by rw [N.mark, N.mark])]

/-- The two ends of each arrow read distinct input slots. -/
theorem edge_ne (s : Bool) (i : Fin 3) : N.slot (s,i) ≠ N.slot (s,Hexagon.next i) := by
  intro e
  have h := N.tail (s,i)
  rw [e, N.head] at h
  exact entries_ne _ _ (Prod.mk.inj h).2.symm

/-- All six slots are distinct. Two different names on a line are
consecutive in one of the two orders around its triangle. -/
theorem inj : Function.Injective N.slot := by
  rintro ⟨s,i⟩ ⟨t,j⟩ eq
  have e := N.tail (s,i)
  rw [eq, N.tail] at e
  have st : t = s := (Prod.mk.inj e).1
  subst t
  have cases3 : ∀ u v : Fin 3, u = v ∨ v = Hexagon.next u ∨ u = Hexagon.next v := by
    decide +kernel
  rcases cases3 i j with h | h | h
  · rw [h]
  · rw [h] at eq
    exact (N.edge_ne _ _ eq).elim
  · rw [h] at eq
    exact (N.edge_ne _ _ eq.symm).elim

/-- One of the two transpositions on the full set of slots. -/
def flip (s : Bool) (i : Fin 3) : Perm (Slot p) :=
  swap (N.slot (s,i)) (N.slot (s,Hexagon.next i))

/-- The product of the two switches for a given pair of omissions. -/
def switches (q : Hexagon.Choice) : Perm (Slot p) :=
  N.flip true q.2 * N.flip false q.1

/-- On its own triple the slot transposition agrees with the switch
in the six-name model. -/
theorem flip_same (s : Bool) (i j : Fin 3) :
    N.flip s i (N.slot (s,j)) = N.slot (s,Hexagon.switch i j) := by
  unfold flip Hexagon.switch
  split
  · subst j; rw [swap_apply_left]
  split
  · subst j; rw [swap_apply_right]
  · apply swap_apply_of_ne_of_ne <;> exact fun e => by
      have h := (Prod.mk.inj (N.inj e)).2
      contradiction

/-- A switch on the other line fixes this slot. -/
theorem flip_other {s t : Bool} (ne : t ≠ s) (i j : Fin 3) :
    N.flip s i (N.slot (t,j)) = N.slot (t,j) := by
  apply swap_apply_of_ne_of_ne <;> exact fun e => ne (Prod.mk.inj (N.inj e)).1

/-- The product acts by the prescribed switch at every named slot. -/
theorem switches_apply (q : Hexagon.Choice) (u : Hexagon.Input) :
    N.switches q (N.slot u) =
      N.slot (u.1, Hexagon.switch (Hexagon.edge q u.1) u.2) := by
  rcases u with ⟨_ | _,i⟩
  · rw [switches, Perm.mul_apply, N.flip_same, N.flip_other (by decide)]
    rfl
  · rw [switches, Perm.mul_apply, N.flip_other (by decide), N.flip_same]
    rfl

/-- The product leaves all other slots unchanged. -/
theorem switches_out (q : Hexagon.Choice) (z : Slot p) (out : ∀ u, z ≠ N.slot u) :
    N.switches q z = z := by
  unfold switches flip
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne (out _) (out _),
    swap_apply_of_ne_of_ne (out _) (out _)]

/-- Read the two sites of a coded completion directly from its two names. -/
theorem facet_eq {q : Hexagon.Choice} (hf : F ∈ X) (hs : T ⊆ F) (hc : B.Codes F q) :
    F = insert (N.site (true,q.2)) (insert (N.site (false,q.1)) T) := by
  have iff (u : Hexagon.Input) :
      u ∈ (F \ T).image B.mark ↔ N.site u ∈ F \ T := by
    constructor
    · intro h
      obtain ⟨x,hx,e⟩ := mem_image.mp h
      rw [← B.inj (sdiff_subset_vertices hf hs hx) (N.mem u) (e.trans (N.mark u).symm)]
      exact hx
    · exact fun h => mem_image.mpr ⟨_,h,N.mark u⟩
  unfold Bipartite.Codes at hc
  refine Subset.antisymm ?_ (insert_subset (mem_sdiff.mp ((iff _).mp (by rw [hc]; simp))).1
    (insert_subset (mem_sdiff.mp ((iff _).mp (by rw [hc]; simp))).1 hs))
  intro x hx
  by_cases ht : x ∈ T
  · exact mem_insert_of_mem (mem_insert_of_mem ht)
  have m := mem_sdiff.mpr ⟨hx,ht⟩
  have e := mem_image_of_mem B.mark m
  rw [hc,mem_insert,mem_singleton] at e
  have go (u) (h : B.mark x = u) : x = N.site u :=
    B.inj (sdiff_subset_vertices hf hs m) (N.mem u) (h.trans (N.mark u).symm)
  rcases e with l | r
  · rw [go _ l]; simp
  · rw [go _ r]; simp

/-- The input names at a switch are unchanged by inserting a contact
on the opposite line. -/
theorem entry_other {x y : Site p} (ne : side x ≠ side y) (c : Bool) :
    entry (insert y T) x c = entry T x c := by
  unfold entry
  rw [pos_support (insert y T), line_insert ne.symm, ← pos_support]

/-- The contact sees the named slots also in the completed grid. -/
theorem contact {q : Hexagon.Choice} (hf : F ∈ X) (hs : T ⊆ F) (hc : B.Codes F q)
    (s : Bool) (c : Bool) :
    entry F (N.site (s,Hexagon.edge q s)) c = entry T (N.site (s,Hexagon.edge q s)) c := by
  rw [N.facet_eq hf hs hc]
  have ne : side (N.site (false,q.1)) ≠ side (N.site (true,q.2)) := by
    simp [N.side_site]
  have self (R : Finset (Site p)) (x : Site p) (hx : x ∉ R) :
      entry (insert x R) x c = entry R x c := by
    unfold entry
    rw [pos_before (insert x R) x le_rfl, erase_insert hx]
  cases s
  · rw [show Hexagon.edge q false = q.1 from rfl, entry_other ne, self T _ (N.outside _)]
  · rw [show Hexagon.edge q true = q.2 from rfl, self _ _ (by
      simp [N.outside, show N.site (true,q.2) ≠ N.site (false,q.1) from
        fun e => ne (congrArg side e.symm)]), entry_other ne.symm]

/-- Undo the two switches of any completed word to read the original
slot permutation. The connection at the ends of the lines is arbitrary. -/
theorem reads {q : Hexagon.Choice} (hf : F ∈ X) (hs : T ⊆ F) (hc : B.Codes F q) :
    ReadsSlots d F σ ↔ ReadsSlots d T (σ * N.switches q) := by
  rw [N.facet_eq hf hs hc]
  let x := N.site (false,q.1)
  let y := N.site (true,q.2)
  have sx : side x = false := N.side_site _
  have sy : side y = true := N.side_site _
  have ne : side y ≠ side x := by rw [sx,sy]; decide
  have ny : y ∉ insert x T := by
    simp [show y ≠ x from fun e => ne (congrArg side e), show y ∉ T from N.outside _]
  have ey : changeAt (insert x T) y = swap (entry T y false) (entry T y true) := by
    rw [changeAt,entry_other ne,entry_other ne]
  rw [readsSlots_repair_iff (mem_insert_self y (insert x T)) (erase_insert ny) sy ey
        (N.tail (true,q.2)) (N.head true q.2),
      readsSlots_repair_iff (mem_insert_self x T) (erase_insert (N.outside _)) sx
        (show changeAt T x = swap (entry T x false) (entry T x true) from rfl)
        (N.tail (false,q.1)) (N.head false q.1), mul_assoc]
  rfl

end Names

end SymFun.HookRibbon.Circular.Tours.LargeLink
