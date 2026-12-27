import StanleyConj.HookRibbonLargeLinkProject
import StanleyConj.HookRibbonLargeLinkComponents

/-!
# Inactive gaps on the shortest line

GPT Astra 6.3, *Integral mixed differences for every hook by a
shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`,
§6 (unpublished). Each inactive chord has both ends in a common gap
of a connected component. The full exterior matching therefore
remains planar on restriction to a connected active set.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Boundary Equiv

variable {p a b i j l : ℕ} {s : Bool} {T F : Finset (Site p)}
  {U : Finset (Finset (Site p))} {d : Bool → ℕ → Bool × ℕ}
  {z : Slot p} {σ : Perm (Slot p)} {ρ : Slot p → ℕ}

/-- If each of two chords avoids a cut and they interleave, the
cut must place them on the same side. -/
theorem same_side {x y u v c e : ℕ} (a : uncrossed c e x y) (b : uncrossed c e u v)
    (cross : ¬ uncrossed x y u v) : insideArc c e x ↔ insideArc c e u := by
  unfold uncrossed insideArc at *
  omega

/-- The positions on the full extended line have distinct Y ends. -/
theorem inj_yEnd (ord : OrderedEnds p a (pos T s)) :
    Set.InjOn (yEnd T s) (↑(extendedInputs p a) : Set ℕ) := by
  intro i hi j hj eq
  by_contra ne
  exact distinct_y ord (mem_extendedInputs.mp hi) (mem_extendedInputs.mp hj) ne eq

/-- The positions on the full extended line have distinct X ends. -/
theorem inj_Xcoord (p a : ℕ) : Set.InjOn (Xcoord p) (↑(extendedInputs p a) : Set ℕ) := by
  intro i hi j hj eq
  by_contra ne
  exact x_ne (mem_extendedInputs.mp hi) (mem_extendedInputs.mp hj) ne eq

/-- Every inactive chord avoids every chord of the full original
word. We use the orientation from Y to X throughout. -/
theorem inactive_uncrossed (ord : OrderedEnds p a (pos T s))
    (hi : i ∈ extendedInputs p a \ active T s a) (hj : j ∈ extendedInputs p a) :
    uncrossed (yEnd T s i) (Xcoord p i) (Xcoord p j) (yEnd T s j) := by
  obtain ⟨m,n⟩ := mem_sdiff.mp hi
  have h : ¬ Interleaves T s i j := fun e => n (mem_active.mpr
    ⟨_,chord_edge ord (mem_extendedInputs.mp m) (mem_extendedInputs.mp hj) e⟩)
  unfold Interleaves at h
  rw [not_not] at h
  unfold yEnd uncrossed insideArc at *
  tauto

/-- In particular all inactive chords have vanishing mutual
comparison differences. -/
theorem inactive_flat (ord : OrderedEnds p a (pos T s)) :
    Flat (extendedInputs p a \ active T s a) (yEnd T s) (Xcoord p) := by
  apply flat_of_uncrossed
  · exact (inj_yEnd ord).mono (coe_subset.mpr sdiff_subset)
  · exact (inj_Xcoord p a).mono (coe_subset.mpr sdiff_subset)
  · exact fun _ _ _ _ => xy_ne.symm
  · exact fun _ hi _ hj _ => (inactive_uncrossed ord hi (mem_sdiff.mp hj).1).symm

/-- Every integer comparison with the ends of an inactive chord
is constant on any connected component of the active graph. -/
theorem inactive_edge (ord : OrderedEnds p a (pos T s))
    (hi : i ∈ extendedInputs p a \ active T s a)
    (e : (chordGraph T s a).Adj j l) :
    Boundary.cmp (yEnd T s i) (Xcoord p j) - Boundary.cmp (Xcoord p i) (Xcoord p j) =
    Boundary.cmp (yEnd T s i) (Xcoord p l) - Boundary.cmp (Xcoord p i) (Xcoord p l) := by
  have out := mem_sdiff.mp hi
  have nj : i ≠ j := fun eq => out.2 (eq.symm ▸ mem_active.mpr ⟨_,e⟩)
  have nl : i ≠ l := fun eq => out.2 (eq.symm ▸ mem_active.mpr ⟨_,e.symm⟩)
  have li := mem_extendedInputs.mp out.1
  exact same_diff xy_ne.symm xy_ne.symm (x_ne li e.1 nj) (x_ne li e.2.1 nl)
    (same_side (inactive_uncrossed ord hi (mem_extendedInputs.mpr e.1))
      (inactive_uncrossed ord hi (mem_extendedInputs.mpr e.2.1)) e.2.2.2.1)

/-- In a connected active graph no inactive chord separates any
chosen active output from any active input. -/
theorem active_gap (ord : OrderedEnds p a (pos T s))
    (conn : OneComponent (chordGraph T s a) (active T s a))
    (hi : i ∈ extendedInputs p a \ active T s a) (hj : j ∈ active T s a) (hl : l ∈ active T s a) :
    Boundary.cmp (yEnd T s i) (yEnd T s j) - Boundary.cmp (Xcoord p i) (yEnd T s j) =
    Boundary.cmp (yEnd T s i) (Xcoord p l) - Boundary.cmp (Xcoord p i) (Xcoord p l) := by
  have li := mem_extendedInputs.mp (mem_sdiff.mp hi).1
  have lj := active_line hj
  have ne : i ≠ j := fun eq => (mem_sdiff.mp hi).2 (eq.symm ▸ hj)
  refine Eq.trans (same_diff (distinct_y ord li lj ne) xy_ne.symm xy_ne (x_ne li lj ne)
    (inactive_uncrossed ord hi (mem_extendedInputs.mpr lj)).symm) ?_
  exact conn (fun x => Boundary.cmp (yEnd T s i) (Xcoord p x) -
    Boundary.cmp (Xcoord p i) (Xcoord p x))
      (fun _ _ _ _ e => inactive_edge ord hi e) _ hj _ hl


/-- **Planarity after restriction.** Given a planar return on the full
extended line, any connected shortest one-line link has a planar
exterior on its active inputs. The projected cut may be arbitrary. -/
theorem ActiveCut.planar (A : ActiveCut U T s a d z) (H : ShortGrid U T s a b)
    (hf : F ∈ U) (sub : T ⊆ F) (read : ReadsSlots d F σ)
    (cy : σ.IsCycleOn (univ : Finset (Slot p)))
    (full : Hits (extendedInputs p a) (selected z s) σ ρ)
    (pl : ∀ i ∈ extendedInputs p a, ∀ j ∈ extendedInputs p a, i ≠ j →
      uncrossed (yEnd T s i) (Xcoord p (fromExit T s d z ρ i))
        (yEnd T s j) (Xcoord p (fromExit T s d z ρ j)))
    (conn : OneComponent (chordGraph T s a) (active T s a)) :
    ∀ i ∈ active T s a, ∀ j ∈ active T s a,
      uncrossed (yEnd T s i) (Xcoord p (A.returnMap i))
        (yEnd T s j) (Xcoord p (A.returnMap j)) := by
  have R := A.restrict H hf sub read cy full
  have flat : Flat (extendedInputs p a) (yEnd T s) (Xcoord p ∘ fromExit T s d z ρ) :=
    flat_of_uncrossed (inj_yEnd H.ordered)
      ((inj_Xcoord p a).comp R.full.2.1 R.full.1) (fun _ _ _ _ => xy_ne.symm) pl
  have small := R.flat flat (inactive_flat H.ordered)
    (fun _ hi _ hj => active_gap H.ordered conn hi hj (R.active.1 hj))
  exact fun _ hi _ hj => uncrossed_of_diff (small _ hi _ hj)

end SymFun.HookRibbon.Circular.Tours.LargeLink
