import StanleyConj.HookRibbonLargeLinkOrbit
import StanleyConj.HookRibbonLargeLinkUsed
import StanleyConj.HookRibbonLargeLinkVarying

/-!
# A common exterior and cut for all completions of a shortest line

In the restriction argument of GPT Astra 6.3, *Integral mixed differences
for every hook by a shelling of the circular complex*, `mixed_hook_tours.md`
at `6a9e64d`, §6 (unpublished), the full traversal between active inputs
is independent of the completion. We use the actual connection rule
at all blank and physical positions and allow the initial cut itself
to be active. No planarity assumption is used here.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {p a b i : ℕ} {s : Bool} {T F : Finset (Site p)} {X : Finset (Finset (Site p))}
  {w : Slot p} {d : Bool → ℕ → Bool × ℕ} {σ : Perm (Slot p)}

/-- The slot with a given pair of grid coordinates. The default
outside the range of the grid is immaterial. -/
def atPair (w : Slot p) (v : Bool × ℕ) : Slot p :=
  if h : v.2 < 2*p then (exists_read v.1 h).choose else w

/-- Reading the constructed slot recovers any valid input. -/
theorem read_atPair (w : Slot p) (s : Bool) (h : i < 2*p) : readSlot (atPair w (s,i)) = (s,i) := by
  rw [atPair,dite_eq_left h]
  exact (exists_read s h).choose_spec

/-- Constructing a slot from its reading is the identity. -/
theorem atPair_read (w z : Slot p) : atPair w (readSlot z) = z := by
  rw [atPair,dite_eq_left (read_lt z)]
  exact read_injective (exists_read _ (read_lt z)).choose_spec

/-- The inputs at which we cut the circuit. -/
def selected (w : Slot p) (s : Bool) (i : ℕ) := atPair w (s,i)

/-- Every active input is on the extended line. -/
theorem active_line (h : i ∈ active T s a) : onLine p a i := (mem_active.mp h).choose_spec.1

/-- A common projection for every traversal above `T`. -/
structure ActiveCut (X : Finset (Finset (Site p))) (T : Finset (Site p)) (s : Bool)
    (a : ℕ) (d : Bool → ℕ → Bool × ℕ) (w : Slot p) where
  hit : Slot p → ℕ
  common : ∀ F ∈ X, T ⊆ F → ∀ σ : Perm (Slot p), ReadsSlots d F σ →
    Hits (active T s a) (selected w s) σ hit

/-- On an unselected slot all completions read the original word.
On the opposite line this follows from one-line support, and on the
variable line from the fixed inactive paths. -/
theorem ShortGrid.skip (H : ShortGrid X T s a b) (hf : F ∈ X) (sub : T ⊆ F)
    (read : ReadsSlots d F σ) (z : Slot p) (miss : ∀ i ∈ active T s a, z ≠ selected w s i) :
    readSlot (σ z) = d (readSlot z).1 (pos T (readSlot z).1 (length p) (readSlot z).2) := by
  rw [read]
  by_cases e : (readSlot z).1 = s
  · have outside : (readSlot z).2 ∉ active T s a := by
      intro h
      apply miss _ h
      rw [selected,← e,Prod.mk.eta,atPair_read]
    rw [e,H.fixed_path hf sub outside]
  have other : (readSlot z).1 = !s := by cases s <;> cases h : (readSlot z).1 <;> simp_all
  rw [other,pos_support F,pos_support T,opposite_unchanged H.line hf sub]

/-- Choose the common projection in one completed circuit. All
transitions outside the active inputs agree with this circuit. -/
theorem ShortGrid.cut (H : ShortGrid X T s a b)
    (cy : ∀ F ∈ X, ∃ σ : Perm (Slot p), ReadsSlots d F σ ∧
      σ.IsCycleOn (univ : Finset (Slot p))) (w : Slot p) : Nonempty (ActiveCut X T s a d w) := by
  obtain ⟨x,hx⟩ := H.nonempty
  obtain ⟨F,hf,_⟩ := mem_biUnion.mp hx
  obtain ⟨hf,sub⟩ := mem_filter.mp hf
  obtain ⟨σ,read,cycle⟩ := cy _ hf
  have inj : Set.InjOn (selected w s) ↑(active T s a) := by
    intro i hi j hj e
    have eq := congrArg readSlot e
    rw [selected,selected,read_atPair w s (active_line hi).1,read_atPair w s (active_line hj).1] at eq
    exact (Prod.mk.inj eq).2
  have ne := card_pos.mp (show 0 < (active T s a).card by have := H.bounds; omega)
  obtain ⟨π,hπ⟩ := hits_exists ne inj (slot_transitive cycle)
  refine ⟨⟨π,fun G hg sub' τ r => ⟨hπ.mem,hπ.named,?_⟩⟩⟩
  intro z miss
  have eq : τ z = σ z := read_injective
    ((H.skip hg sub' r z miss).trans (H.skip hf sub read z miss).symm)
  rw [eq,hπ.skip _ miss]

namespace ActiveCut

variable (A : ActiveCut X T s a d w)

/-- The first active slot encountered from the original cut. -/
def root := A.hit w

/-- The first active input reached from an output on the variable
line, starting with the connection rule at that output. -/
def exterior (j : ℕ) := A.hit (atPair w (d s j))

/-- First-return dynamics use the output permutation of the current
completion followed by the same exterior in every case. -/
theorem orbit (hf : F ∈ X) (sub : T ⊆ F) (read : ReadsSlots d F σ) :
    Orbit (active T s a) (selected w s) σ A.hit (A.exterior ∘ pos F s (length p)) := by
  refine ⟨A.common F hf sub σ read,fun i hi => ?_⟩
  have eq := read (selected w s i)
  rw [selected,read_atPair _ _ (active_line hi).1] at eq
  dsimp only at eq
  rw [Function.comp_apply,exterior,← eq,atPair_read]
  rfl

/-- Visit list on just the active names. -/
def order (F : Finset (Site p)) :=
  itinerary (active T s a) (A.exterior ∘ pos F s (length p)) A.root

/-- All active names and only those names occur in the compressed
order of any completed tour. -/
theorem mem_order (hf : F ∈ X) (sub : T ⊆ F) (read : ReadsSlots d F σ)
    (cy : σ.IsCycleOn (univ : Finset (Slot p))) : i ∈ A.order F ↔ i ∈ active T s a := by
  have h := A.orbit hf sub read
  refine ⟨fun hi => ?_,fun hi => h.visits (slot_transitive cy) w hi⟩
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
  exact h.closed _ _

end ActiveCut

end SymFun.HookRibbon.Circular.Tours.LargeLink
