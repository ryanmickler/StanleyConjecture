import StanleyConj.HookRibbonLargeLinkCycle
import StanleyConj.HookRibbonLargeLinkGrid
import StanleyConj.HookRibbonToursRidgeEntries

/-!
# The two triangles when the omissions are on different lines

GPT Astra 6.3, *Integral mixed differences for every hook by a shelling
of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`, Theorem 7,
§6, "Two disks", and *A Boolean interval partition of the residual
circular complex*, `residual_tour.md` at `8709e14`, §§3–5 (unpublished).

The single-line entry comparison applies even when the opposite line
is incomplete. It forces at most three repairs per line, and if all
three occur their ordered pairs form a directed triangle.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset

variable {p a b d : ℕ} {s : Bool} {X : Finset (Finset (Site p))}
  {T : Finset (Site p)} {x y : Site p}

/-- Each facet restricts to a largest support on each line, with
the two ranks exchanged on the second line. -/
def LineRanks (X : Finset (Finset (Site p))) (a b : ℕ) : Prop :=
  ∀ F ∈ X, ∀ s : Bool, lineSupport F s ∈ supports p (if s then b else a) (if s then a else b)

/-- Every completion adds one site on each of the two lines. -/
def Split (X : Finset (Finset (Site p))) (T : Finset (Site p)) : Prop :=
  ∀ x y, Joins X T x y → side x ≠ side y

/-- A site on the other line does not change this line's support. -/
theorem line_insert (ne : side x ≠ s) : lineSupport (insert x T) s = lineSupport T s := by
  ext u
  have h : lineSite s u ≠ x := by
    intro e
    apply ne
    rw [← e]
    cases s <;> rfl
  simp [lineSupport, h]

/-- If any pair lies on one line, that pair already uses up the two
available positions. Thus all vertices lie on that line. -/
theorem line_or_split (lines : LineRanks X a b) :
    (∃ s, ∀ x ∈ vertices X T, side x = s) ∨ Split X T := by
  by_cases h : Split X T
  · exact Or.inr h
  unfold Split at h
  push Not at h
  obtain ⟨x,y,xy,eq⟩ := h
  left
  refine ⟨side x, ?_⟩
  intro u hu
  obtain ⟨F,hf,hu⟩ := mem_biUnion.mp hu
  obtain ⟨hf,sub⟩ := mem_filter.mp hf
  obtain ⟨hu,nt⟩ := mem_sdiff.mp hu
  by_contra ne
  have ht := lines _ xy.2.2.2 (side u)
  rw [line_insert (by rw [← eq]; exact Ne.symm ne), line_insert (Ne.symm ne)] at ht
  have same : lineSupport T (side u) = lineSupport F (side u) := by
    refine eq_of_subset_of_card_le (fun z hz =>
      mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp hz).2⟩) ?_
    rw [(mem_supports.mp ht).1, (mem_supports.mp (lines F hf (side u))).1]
  have e : lineSite (side u) (localSite u) = u := by cases u <;> rfl
  have hm : localSite u ∈ lineSupport T (side u) := by
    rw [same]
    exact mem_filter.mpr ⟨mem_univ _,by rwa [e]⟩
  exact nt (e ▸ (mem_filter.mp hm).2)

/-- Ordered comparisons on the same line must share a name in opposite
positions. Here the entries are read on the original face. -/
def OppositeEntries (X : Finset (Finset (Site p))) (T : Finset (Site p)) : Prop :=
  ∀ x ∈ vertices X T, ∀ y ∈ vertices X T, side x = side y → x ≠ y →
    entry T x true = entry T y false ∨ entry T y true = entry T x false

/-- Restricting a split completion to either line removes all dependence
on the other omission. Hence we can compare any two choices on that line. -/
theorem Split.entries (split : Split X T) (lines : LineRanks X a b)
    (pure : ∀ F ∈ X, F.card = d) (ht : T.card + 2 = d) : OppositeEntries X T := by
  have one (x) (hx : x ∈ vertices X T) :
      lineSupport (insert x T) (side x) ∈
        supports p (if side x then b else a) (if side x then a else b) ∧ x ∉ T := by
    obtain ⟨y,h⟩ := partner pure ht hx
    have e := lines _ h.2.2.2 (side x)
    rw [line_insert (split _ _ h).symm] at e
    exact ⟨e,h.2.1⟩
  intro x hx y hy eq ne
  obtain ⟨fx,nx⟩ := one x hx
  obtain ⟨fy,ny⟩ := one y hy
  obtain ⟨c,e⟩ := opposite_entries_general fx (by rw [eq]; exact fy)
    (mem_insert_self x T) (mem_insert_self y T) ne
    (by rw [erase_insert nx, erase_insert ny]) eq
  rw [erase_insert nx] at e
  cases c
  · exact Or.inr e.symm
  · exact Or.inl e

/-- Give the anchor comparison index zero, the comparison starting at
its head index one and any remaining comparison index two. -/
def index (T : Finset (Site p)) (anchor x : Site p) : Fin 3 :=
  if x = anchor then 0 else if entry T x false = entry T anchor true then 1 else 2

/-- A labelling of the used sites by the two directed triangles.
The last condition records the actual shared slot at a head and tail. -/
structure Triangles (X : Finset (Finset (Site p))) (T : Finset (Site p))
    extends Bipartite X T where
  line : ∀ x, (mark x).1 = side x
  next : ∀ x ∈ vertices X T, ∀ y ∈ vertices X T, side x = side y →
    (mark y).2 = Hexagon.next (mark x).2 → entry T x true = entry T y false

/-- The entry comparison makes the index injective on each side and
forces the orientation of the triangle. -/
theorem Split.triangles (split : Split X T) (lines : LineRanks X a b)
    (pure : ∀ F ∈ X, F.card = d) (ht : T.card + 2 = d) (hv : (vertices X T).Nonempty) :
    Nonempty (Triangles X T) := by
  have occ (s : Bool) : ∃ x ∈ vertices X T, side x = s := by
    obtain ⟨x,hx⟩ := hv
    obtain ⟨y,h⟩ := partner pure ht hx
    by_cases e : side x = s
    · exact ⟨x,hx,e⟩
    · exact ⟨y,h.symm.vertex,by have := split _ _ h; cases s <;> grind⟩
  choose z hz zs using occ
  have dir := split.entries lines pure ht
  let mark := fun x => (side x, index T (z (side x)) x)
  have pair (x) (hx : x ∈ vertices X T) (y) (hy : y ∈ vertices X T)
      (eq : side x = side y) (ne : x ≠ y) :
      (mark x).2 ≠ (mark y).2 ∧
      ((mark y).2 = Hexagon.next (mark x).2 → entry T x true = entry T y false) := by
    let u := z (side x)
    have hu : u ∈ vertices X T := hz _
    have ux : u ≠ x → entry T u true = entry T x false ∨ entry T x true = entry T u false :=
      dir u hu x hx (zs _)
    have uy : u ≠ y → entry T u true = entry T y false ∨ entry T y true = entry T u false :=
      dir u hu y hy ((zs _).trans eq)
    have xy := dir x hx y hy eq ne
    have un := entries_ne T u
    have xn := entries_ne T x
    have yn := entries_ne T y
    change index T (z (side x)) x ≠ index T (z (side y)) y ∧
      (index T (z (side y)) y = Hexagon.next (index T (z (side x)) x) → _)
    rw [← eq]
    change index T u x ≠ index T u y ∧ (index T u y = Hexagon.next (index T u x) → _)
    unfold index
    have a : Hexagon.next 0 = 1 := rfl
    have b : Hexagon.next 1 = 2 := rfl
    have c : Hexagon.next 2 = 0 := rfl
    grind
  refine ⟨⟨⟨mark,?_,split⟩,fun _ => rfl,?_⟩⟩
  · intro x hx y hy e
    by_contra ne
    exact (pair x hx y hy (congrArg Prod.fst e) ne).1 (congrArg Prod.snd e)
  · intro x hx y hy eq e
    by_cases ne : x = y
    · subst y
      have diff : ∀ i : Fin 3, i ≠ Hexagon.next i := by decide +kernel
      exact (diff _ e).elim
    exact (pair x hx y hy eq ne).2 e

/-- Either all used sites lie on one line or the two triples of sites
are directed triangles and all six names occur. -/
def LineCases (X : Finset (Finset (Site p))) (T : Finset (Site p)) : Prop :=
  (∃ s, ∀ x ∈ vertices X T, side x = s) ∨
  (Split X T ∧ ∃ B : Triangles X T, ∀ u, ∃ x ∈ vertices X T, B.mark x = u)

/-- The line dichotomy for any rank sum with the single-line support
condition and opposite signs on ridges. -/
theorem line_cases {Z : Type*} {M : Machine (Site p) Z}
    (lines : LineRanks X a b) (pure : ∀ F ∈ X, F.card = d) (opp : M.Opposite X)
    (ht : T.card + 2 = d) (hi : Interior X T) (hv : 5 ≤ (vertices X T).card) :
    LineCases X T := by
  rcases line_or_split (T := T) lines with h | split
  · exact Or.inl h
  obtain ⟨B⟩ := split.triangles lines pure ht (card_pos.mp (by omega))
  exact Or.inr ⟨split, B, B.onto pure ht hi opp hv⟩

/-- A large ordinary interior link has all sites on one line or uses
all three ordered comparisons on each line. -/
theorem ordinary_line_cases {T : Finset (Site (a+b+1))}
    (ht : T.card + 2 = (a+b+1)^2 - 1) (hi : Interior (circularFacets a b) T)
    (hv : 5 ≤ (vertices (circularFacets a b) T).card) : LineCases (circularFacets a b) T :=
  line_cases (a := a) (b := b) (fun _ h => facet_line h)
    (fun _ h => card_facet h) (opposite_holds a b) ht hi hv

/-- The general ridge comparison gives the opposite signs needed by
the two-disk count for the residual tour in positive ranks. -/
theorem residual_opposite (ha : 0 < a) (hb : 0 < b) :
    (residualGrid a b).Opposite (residualFacets a b) :=
  Residual.opposite_holds ha hb

/-- The line dichotomy for large residual interior links at positive
ranks. The entry comparison uses all the slots, including the extra one. -/
theorem residual_line_cases {T : Finset (Site (a+b))} (ha : 0 < a) (hb : 0 < b)
    (ht : T.card + 2 = (a+b)^2) (hi : Interior (residualFacets a b) T)
    (hv : 5 ≤ (vertices (residualFacets a b) T).card) : LineCases (residualFacets a b) T :=
  line_cases (a := a) (b := b) (fun _ h => Residual.facet_line h)
    (fun _ h => residual_card h) (residual_opposite ha hb) ht hi hv

end SymFun.HookRibbon.Circular.Tours.LargeLink
