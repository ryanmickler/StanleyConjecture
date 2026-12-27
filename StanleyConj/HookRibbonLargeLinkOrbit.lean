import StanleyConj.HookRibbonLargeLinkReturn
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Orbit order at a prescribed finite set of inputs

This is the variable-size first return for GPT Astra 6.3, *Integral
mixed differences for every hook by a shelling of the circular complex*,
`mixed_hook_tours.md` at `6a9e64d`, §6, "Restricting to the interacting
arcs" (unpublished). Names need not be consecutive. We retain exactly
one visit to each selected input and preserve its first-visit order.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset

variable {α : Type*} {V : Finset ℕ} {e : ℕ → α} {π : α → ℕ} {f : α → α} {g : ℕ → ℕ}

/-- Projection to the first hit of one of the slots indexed by `V`,
counting the current slot if it is already selected. -/
structure Hits (V : Finset ℕ) (e : ℕ → α) (f : α → α) (π : α → ℕ) : Prop where
  mem : ∀ z, π z ∈ V
  named : ∀ i ∈ V, π (e i) = i
  skip : ∀ z, (∀ i ∈ V, z ≠ e i) → π (f z) = π z

/-- Every transitive circuit has a first return to a nonempty
selection of distinct slots. -/
theorem hits_exists (ne : V.Nonempty) (inj : Set.InjOn e ↑V) (cy : Hexagon.Transitive f) :
    ∃ π, Hits V e f π := by
  classical
  obtain ⟨a,ha⟩ := ne
  have ex (z : α) : ∃ n, ∃ i ∈ V, f^[n] z = e i := by
    obtain ⟨n,hn⟩ := cy z (e a)
    exact ⟨n,a,ha,hn⟩
  let m := fun z => Nat.find (ex z)
  choose π hπ using fun z => Nat.find_spec (ex z)
  refine ⟨π,fun z => (hπ z).1,?_,?_⟩
  · intro i hi
    have zero : m (e i) = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (ex _) ⟨i,hi,rfl⟩)
    apply inj (hπ _).1 hi
    have h : f^[m (e i)] (e i) = e (π (e i)) := (hπ _).2
    rwa [zero,Function.iterate_zero_apply,eq_comm] at h
  · intro z out
    have le : m z ≤ m (f z) + 1 := Nat.find_min' (ex z)
      ⟨π (f z),(hπ _).1,by rw [Function.iterate_succ_apply]; exact (hπ _).2⟩
    have hz : f^[m z] z = e (π z) := (hπ _).2
    have ge : m (f z) + 1 ≤ m z := by
      cases he : m z with
      | zero => rw [he,Function.iterate_zero_apply] at hz; exact (out _ (hπ _).1 hz).elim
      | succ n =>
        rw [he,Function.iterate_succ_apply] at hz
        exact Nat.succ_le_succ (Nat.find_min' (ex _) ⟨π z,(hπ _).1,hz⟩)
    apply inj (hπ _).1 (hπ _).1
    rw [le.antisymm ge,Function.iterate_succ_apply] at hz
    exact (hπ (f z)).2.symm.trans hz

/-- The induced transition at a selected input. -/
structure Orbit (V : Finset ℕ) (e : ℕ → α) (f : α → α) (π : α → ℕ) (g : ℕ → ℕ) : Prop
    extends Hits V e f π where
  advance : ∀ i ∈ V, π (f (e i)) = g i

/-- The rooted order of the selected inputs in the compressed tour. -/
def itinerary (V : Finset ℕ) (g : ℕ → ℕ) (r : ℕ) : List ℕ :=
  (List.range V.card).map fun k => g^[k] r

namespace Orbit

variable (A : Orbit V e f π g)
include A

/-- Projection of any full prefix produces a compressed prefix, and
each of its earlier names was visited in the full prefix. -/
theorem project_prefix (z : α) (n : ℕ) :
    ∃ k, π (f^[n] z) = g^[k] (π z) ∧
      ∀ i < k, ∃ j < n, f^[j] z = e (g^[i] (π z)) := by
  induction n with
  | zero => exact ⟨0,rfl,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨k,eq,old⟩ := ih
    rw [Function.iterate_succ_apply']
    by_cases h : ∃ i ∈ V, f^[n] z = e i
    · obtain ⟨i,hi,m⟩ := h
      rw [m,A.named _ hi] at eq
      refine ⟨k+1,by rw [m,A.advance _ hi,Function.iterate_succ_apply',← eq],?_⟩
      intro l hl
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with lt|rfl
      · obtain ⟨j,hj,e'⟩ := old _ lt
        exact ⟨j,by omega,e'⟩
      · exact ⟨n,by omega,by rw [← eq,m]⟩
    · push Not at h
      exact ⟨k,(A.skip _ h).trans eq,fun l hl => by
        obtain ⟨j,hj,e'⟩ := old _ hl
        exact ⟨j,by omega,e'⟩⟩

/-- All iterates from the projected cut remain in the selected set. -/
theorem closed (z : α) (n : ℕ) : g^[n] (π z) ∈ V := by
  induction n with
  | zero => exact A.mem _
  | succ n h => rw [Function.iterate_succ_apply',← A.advance _ h]; exact A.mem _

variable (cy : Hexagon.Transitive f)
include cy

/-- A full circuit visits every selected input in the first `V.card`
steps of the compressed orbit. -/
theorem visits (z : α) {u : ℕ} (hu : u ∈ V) : u ∈ itinerary V g (π z) := by
  obtain ⟨m,hm⟩ := cy z (e u)
  obtain ⟨k,hk,_⟩ := A.project_prefix z m
  rw [hm,A.named _ hu] at hk
  have ex : ∃ n, g^[n] (π z) = u := ⟨k,hk.symm⟩
  let n := Nat.find ex
  have hit : g^[n] (π z) = u := Nat.find_spec ex
  have ne (i j : ℕ) (lt : i < j) (hj : j ≤ n)
      (eq : g^[i] (π z) = g^[j] (π z)) : False := by
    apply Nat.find_min ex (show n-j+i < n by omega)
    rw [Function.iterate_add_apply,eq,← Function.iterate_add_apply,Nat.sub_add_cancel hj,hit]
  let h : Fin (n+1) → ↥V := fun i => ⟨_,A.closed z i⟩
  have inj : Function.Injective h := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with lt|e'|gt
    · exact (ne _ _ lt (by omega) (congrArg Subtype.val eq)).elim
    · exact Fin.ext e'
    · exact (ne _ _ gt (by omega) (congrArg Subtype.val eq.symm)).elim
  have bound := Fintype.card_le_of_injective _ inj
  simp at bound
  exact List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),hit⟩

/-- An earlier name in the compressed order is seen strictly before
every hit of a later name, including when the cut is selected. -/
theorem earlier {z : α} {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V)
    (lt : (itinerary V g (π z)).idxOf u < (itinerary V g (π z)).idxOf v)
    {n : ℕ} (hn : f^[n] z = e v) : ∃ j < n, f^[j] z = e u := by
  obtain ⟨k,eq,old⟩ := A.project_prefix z n
  rw [hn,A.named _ hv] at eq
  have lower : (itinerary V g (π z)).idxOf v ≤ k := by
    by_cases h : k < V.card
    · apply Nat.le_of_lt_succ
      rw [← List.mem_take_iff_idxOf_lt (A.visits cy z hv)]
      simp only [itinerary,← List.map_take,List.take_range]
      exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),eq.symm⟩
    · have a := List.idxOf_lt_length_of_mem (A.visits cy z hv)
      simp only [itinerary,List.length_map,List.length_range] at a
      unfold itinerary
      omega
  have hit := List.getElem_idxOf (List.idxOf_lt_length_of_mem (A.visits cy z hu))
  simp only [itinerary,List.getElem_map,List.getElem_range] at hit
  obtain ⟨j,hj,h⟩ := old _ (lt.trans_le lower)
  unfold itinerary at h
  rw [hit] at h
  exact ⟨j,hj,h⟩

end Orbit

end SymFun.HookRibbon.Circular.Tours.LargeLink
