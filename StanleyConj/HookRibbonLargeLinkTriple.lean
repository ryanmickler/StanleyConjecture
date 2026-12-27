import StanleyConj.HookRibbonLargeLinkSplit
import StanleyConj.HookRibbonLargeLinkReflection

/-!
# The order of the three switched paths on each line

For the two disks of GPT Astra 6.3, *Integral mixed differences for every
hook by a shelling of the circular complex*, `mixed_hook_tours.md` at
`6a9e64d`, §6, and *A Boolean interval partition of the residual circular
complex*, `residual_tour.md` at `559f43b`, §3, Lemma 3 (unpublished), the
third site precludes a second repair of the same label. We deduce the
order of the four ends of each consecutive pair by the grid inequalities.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {p a b D : ℕ} {s : Bool} {T F : Finset (Site p)}
  {d : Bool → ℕ → Bool × ℕ} {x : Site p}

/-- A same-label repair of a single line is witnessed by inserting
another site on the original face. -/
theorem site_of_repair (hx : x ∉ T)
    (hf : lineSupport (insert x T) (side x) ∈ supports p a b)
    (rep : LineRepair a b (insert x T) x) :
    ∃ y, side y = side x ∧ y ∉ T ∧ x ≠ y ∧
      lineSupport (insert y T) (side x) ∈ supports p a b ∧
      label (lineSupport (insert y T) (side x)) = label (lineSupport (insert x T) (side x)) := by
  obtain ⟨L,hl,eq,sub,miss⟩ := rep
  rw [erase_insert hx] at sub
  have e := line_erase (insert x T) x
  rw [erase_insert hx] at e
  have card : (lineSupport T (side x)).card + 1 = L.card := by
    rw [e,card_erase_of_mem (mem_line (mem_insert_self x T)),(mem_supports.mp hl).1]
    have := (mem_supports.mp hf).1
    have pos := card_pos.mpr (show (lineSupport (insert x T) (side x)).Nonempty from
      ⟨_,mem_line (mem_insert_self x T)⟩)
    omega
  obtain ⟨v,hv,ev⟩ := exists_erase_eq sub card
  let y := lineSite (side x) v
  have sy : side y = side x := by cases x <;> rfl
  have ly : localSite y = v := by cases x <;> rfl
  have ny : y ∉ T := by
    intro hy
    have m := mem_line hy
    rw [sy,ly,← ev] at m
    exact notMem_erase _ _ m
  have out : lineSupport (insert y T) (side x) = L := by
    have same := line_erase (insert y T) y
    have m := mem_line (mem_insert_self y T)
    rw [erase_insert ny,sy,ly,← ev] at same
    rw [sy,ly] at m
    exact (insert_erase m).symm.trans ((congrArg (insert v) same.symm).trans (insert_erase hv))
  refine ⟨y,sy,ny,?_,out.symm ▸ hl,by rw [out,eq]⟩
  intro h
  exact miss (by rw [h,ly]; exact hv)

/-- Three ordered comparisons on a common face. Each one by itself
completes the given line support. -/
structure Triple (T : Finset (Site p)) (s : Bool) (a b : ℕ) where
  site : Fin 3 → Site p
  line : ∀ i, side (site i) = s
  outside : ∀ i, site i ∉ T
  support : ∀ i, lineSupport (insert (site i) T) s ∈ supports p a b
  chain : ∀ i, entry T (site i) true = entry T (site (Hexagon.next i)) false
  inj : Function.Injective (fun i => entry T (site i) false)

/-- The three used sites of one line have the single-line support
property. It follows by forgetting the opposite omission in a facet. -/
def SplitReturn.triple (A : SplitReturn (pairedFacets p a b) T d)
    (pure : ∀ F ∈ pairedFacets p a b, F.card = D) (ht : T.card + 2 = D) (s : Bool) :
    Triple T s (if s then b else a) (if s then a else b) where
  site i := A.names.site (s,i)
  line i := A.names.side_site _
  outside i := A.names.outside _
  support i := by
    obtain ⟨y,hy⟩ := partner pure ht (A.names.mem (s,i))
    have ne := A.triangle.parts _ _ hy
    rw [A.names.mark, A.triangle.line] at ne
    have h := paired_line hy.2.2.2 s
    rw [line_insert (Ne.symm ne)] at h
    exact h
  chain i := (Prod.mk.inj ((A.names.head s i).symm.trans (A.names.tail _))).2
  inj := by
    intro i j e
    change entry T (A.names.site (s,i)) false = entry T (A.names.site (s,j)) false at e
    have h : A.names.slot (s,i) = A.names.slot (s,j) := by
      apply read_injective
      rw [A.names.tail,A.names.tail,e]
    exact (Prod.mk.inj (A.names.inj h)).2

namespace Triple

variable (H : Triple T s a b)

/-- The input slot number of a directed triangle edge. -/
def idx (i : Fin 3) := entry T (H.site i) false

/-- The output slot number before any switch. -/
def out (T : Finset (Site p)) (s : Bool) (k : ℕ) := pos T s (length p) k

/-- A named comparison and the next one are different sites. -/
theorem ne (i : Fin 3) : H.site i ≠ H.site (Hexagon.next i) := by
  intro e
  exact entries_ne T (H.site i) ((congrArg (fun x => entry T x false) e).trans (H.chain i).symm)

/-- The line cannot have a second repair with the same label. Reversing
both names would share its first name with the next comparison. -/
theorem no_repair (i : Fin 3) : ¬ LineRepair a b (insert (H.site i) T) (H.site i) := by
  intro rep
  let j := Hexagon.next i
  have hf : lineSupport (insert (H.site i) T) (side (H.site i)) ∈ supports p a b := by
    rw [H.line]; exact H.support i
  obtain ⟨y,sy,ny,ne,hy,lab⟩ := site_of_repair (H.outside i) hf rep
  have hj : lineSupport (insert (H.site j) T) (side (H.site i)) ∈ supports p a b := by
    rw [H.line]; exact H.support j
  have same : side (H.site i) = side y := sy.symm
  have flip := opposite_entries_of_label_general hf (by rw [sy]; exact hy)
    (mem_insert_self _ T) (mem_insert_self y T) ne
    (by rw [erase_insert (H.outside _),erase_insert ny]) same
    (by rw [← same]; exact lab.symm)
  have hy0 := flip true
  have hy1 := flip false
  simp only [erase_insert (H.outside _), Bool.not_true, Bool.not_false] at hy0 hy1
  have eq : entry T y false = entry T (H.site j) false := hy0.symm.trans (H.chain _)
  have diff : y ≠ H.site j := by
    intro e
    rw [e, H.chain j] at hy1
    have n : ∀ k : Fin 3, k ≠ Hexagon.next (Hexagon.next k) := by decide +kernel
    exact n i (H.inj hy1)
  have hj' : side (H.site j) = side y := by rw [sy,H.line,H.line]
  rw [← sy] at hy hj
  obtain ⟨c,hc⟩ := opposite_entries_general hy (by rwa [hj']) (mem_insert_self _ T)
    (mem_insert_self _ T) diff (by rw [erase_insert ny,erase_insert (H.outside _)]) hj'.symm
  rw [erase_insert ny] at hc
  cases c
  · exact entries_ne T (H.site j) (eq.symm.trans hc)
  · exact entries_ne T y (eq.trans hc.symm)

/-- Every named path belongs to the extended line. One switch moves
the path and the following switch fixes it, whereas the exits of
fixed blanks agree in all supports. -/
theorem on_line (i : Fin 3) : onLine p a (H.idx i) := by
  refine ⟨entry_bound _ _ _, ?_⟩
  intro low
  by_contra h
  let j := Hexagon.next i
  let k := Hexagon.next j
  have n1 : ∀ u, Hexagon.next u ≠ u := by decide +kernel
  have n2 : ∀ u, u ≠ Hexagon.next (Hexagon.next u) := by decide +kernel
  have ji : H.idx j ≠ H.idx i := H.inj.ne (n1 i)
  have ik : H.idx i ≠ H.idx k := H.inj.ne (n2 i)
  have fixed (q : Fin 3) := fixed_blank_exits_general (H.support q) low h
  have eq := (fixed i).trans (fixed j).symm
  rw [repair_exit (mem_insert_self _ _) (H.line i),repair_exit (mem_insert_self _ _) (H.line j),
    erase_insert (H.outside i),erase_insert (H.outside j)] at eq
  have e := (pos T s (length p)).injective eq
  simp only [changeAt,H.chain] at e
  change swap (H.idx i) (H.idx j) (H.idx i) = swap (H.idx j) (H.idx k) (H.idx i) at e
  rw [swap_apply_left,swap_apply_of_ne_of_ne ji.symm ik] at e
  exact ji e

end Triple

end SymFun.HookRibbon.Circular.Tours.LargeLink
