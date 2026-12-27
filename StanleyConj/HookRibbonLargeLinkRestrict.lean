import StanleyConj.HookRibbonLargeLinkWinning

/-!
# Restricting a full return to the active paths

For §6, "Restricting to the interacting arcs", of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, `mixed_hook_tours.md` at `6a9e64d` (unpublished).
The omitted paths outside the active set are unchanged. The first
return to each selection is bijective even when evaluated at the
original word, which need not be a single cycle.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

section

variable {α : Type*} {V W : Finset ℕ} {e : ℕ → α} {f : α → α}
  {π ρ : α → ℕ} {g : ℕ → ℕ}

/-- First projecting to a larger selection has no effect on the
first hit of the smaller selection. -/
theorem Hits.restrict (A : Hits V e f π) (B : Hits W e f ρ) (sub : V ⊆ W)
    (cy : Hexagon.Transitive f) (z : α) : π (e (ρ z)) = π z := by
  have step (x : α) (h : π (e (ρ (f x))) = π (f x)) : π (e (ρ x)) = π x := by
    by_cases m : ∃ i ∈ W, x = e i
    · obtain ⟨i,hi,rfl⟩ := m
      rw [B.named i hi]
    push Not at m
    rw [← B.skip x m,h,A.skip x (fun i hi => m _ (sub hi))]
  obtain ⟨n,hn⟩ := cy z (e (ρ z))
  suffices ∀ (n : ℕ) (x : α), f^[n] x = e (ρ z) → π (e (ρ x)) = π x from this n z hn
  intro m
  induction m with
  | zero =>
    intro x hx
    rw [Function.iterate_zero_apply] at hx
    rw [hx,B.named _ (B.mem z)]
  | succ m ih =>
    intro x hx
    rw [Function.iterate_succ_apply] at hx
    exact step x (ih _ hx)

/-- The first return of a transitive circuit permutes its selected
inputs. Start just after a given input to find its predecessor. -/
theorem Orbit.bijective (A : Orbit V e f π g) (cy : Hexagon.Transitive f) :
    Set.BijOn g ↑V ↑V := by
  have maps : Set.MapsTo g ↑V ↑V := fun i hi => (A.advance i hi) ▸ A.mem (f (e i))
  have surj : Set.SurjOn g ↑V ↑V := by
    intro i hi
    obtain ⟨k,_,eq⟩ := List.mem_map.mp (A.visits cy (f (e i)) hi)
    change g^[k] (π (f (e i))) = i at eq
    rw [A.advance i hi,← Function.iterate_succ_apply,Function.iterate_succ_apply'] at eq
    refine ⟨g^[k] i,?_,eq⟩
    exact (A.named i hi) ▸ A.closed (e i) k
  exact ⟨maps,injOn_of_surjOn_of_card_le g maps surj le_rfl,surj⟩

/-- Replacing the completed exits by the original exits preserves
bijectivity on a selection if the exits agree off the selection. -/
theorem bijective_exits {u v : Perm ℕ} {k : ℕ → ℕ} (h : Set.BijOn (k ∘ u) ↑V ↑V)
    (agree : ∀ i ∉ V, u i = v i) : Set.BijOn (k ∘ v) ↑V ↑V := by
  have pre (i : ℕ) (hi : i ∈ V) : u.symm (v i) ∈ V := by
    by_contra hn
    have eq := agree _ hn
    rw [apply_symm_apply] at eq
    exact hn ((v.injective eq) ▸ hi)
  have maps : Set.MapsTo (k ∘ v) ↑V ↑V := by
    intro i hi
    have m := h.1 (pre i hi)
    rwa [Function.comp_apply,apply_symm_apply] at m
  have inj : Set.InjOn (k ∘ v) ↑V := by
    intro i hi j hj eq
    have r := h.2.1 (pre _ hi) (pre _ hj) (by simpa only [Function.comp_apply,apply_symm_apply] using eq)
    exact v.injective (u.symm.injective r)
  exact ⟨maps,inj,surjOn_of_injOn_of_card_le _ maps inj le_rfl⟩

/-- On the full line `r` records the next active input from an
original output, and `k` from an input. At inactive names those
two values coincide. The full exterior matching is `u`. -/
structure Restriction (V W : Finset ℕ) (r k u : ℕ → ℕ) : Prop where
  sub : V ⊆ W
  active : Set.BijOn r ↑V ↑V
  full : Set.BijOn u ↑W ↑W
  enter : ∀ i ∈ V, k i = i
  skip : ∀ i ∈ W, i ∉ V → k i = r i
  exit : ∀ i ∈ W, k (u i) = r i

end

variable {V : Finset ℕ} {p a b : ℕ} {ρ : Slot p → ℕ} {s : Bool} {T F : Finset (Site p)} {U : Finset (Finset (Site p))}
  {d : Bool → ℕ → Bool × ℕ} {z : Slot p} {σ : Perm (Slot p)}

/-- Return from the Y endpoint originally matched to input `i`,
computed by applying the connection and then projecting. -/
noncomputable def fromExit (T : Finset (Site p)) (s : Bool) (d : Bool → ℕ → Bool × ℕ)
    (z : Slot p) (ρ : Slot p → ℕ) (i : ℕ) :=
  ρ (atPair z (d s (pos T s (length p) i)))

/-- The first return computed at the original word is a bijection
for any selection between the active set and the full extended line. -/
theorem ShortGrid.return_bijective (H : ShortGrid U T s a b)
    (hf : F ∈ U) (sub : T ⊆ F) (read : ReadsSlots d F σ)
    (cy : σ.IsCycleOn (univ : Finset (Slot p)))
    (lo : active T s a ⊆ V) (hi : V ⊆ extendedInputs p a)
    (proj : Hits V (selected z s) σ ρ) :
    Set.BijOn (fromExit T s d z ρ) ↑V ↑V := by
  let k := fun j => ρ (atPair z (d s j))
  have A : Orbit V (selected z s) σ ρ (k ∘ pos F s (length p)) := by
    refine ⟨proj,fun i hv => ?_⟩
    have eq := read (selected z s i)
    rw [selected,read_atPair _ _ (mem_extendedInputs.mp (hi hv)).1] at eq
    dsimp only at eq
    rw [Function.comp_apply]
    unfold k
    rw [← eq,atPair_read]
    rfl
  exact bijective_exits (v := pos T s (length p)) (A.bijective (slot_transitive cy))
    fun i hn => H.fixed_path hf sub (fun h => hn (lo h)) _

/-- The cut on active inputs is the restriction of the full return.
The intermediate labels are projections from the input slots. -/
theorem ActiveCut.restrict (A : ActiveCut U T s a d z) (H : ShortGrid U T s a b)
    (hf : F ∈ U) (sub : T ⊆ F) (read : ReadsSlots d F σ)
    (cy : σ.IsCycleOn (univ : Finset (Slot p)))
    (full : Hits (extendedInputs p a) (selected z s) σ ρ) :
    Restriction (active T s a) (extendedInputs p a) A.returnMap (A.hit ∘ selected z s)
      (fromExit T s d z ρ) := by
  have lo : active T s a ⊆ extendedInputs p a := fun _ h => mem_extendedInputs.mpr (active_line h)
  have active := A.common F hf sub σ read
  refine ⟨lo,H.return_bijective hf sub read cy (Subset.refl _) lo active,
    H.return_bijective hf sub read cy lo (Subset.refl _) full,active.named,?_,
    fun _ _ => active.restrict full lo (slot_transitive cy) _⟩
  intro i hi ni
  have miss (j : ℕ) (hj : j ∈ LargeLink.active T s a) (e : selected z s i = selected z s j) :
      False := by
    have eq := congrArg readSlot e
    rw [selected,selected,read_atPair _ _ (mem_extendedInputs.mp hi).1,
      read_atPair _ _ (active_line hj).1] at eq
    exact ni ((Prod.mk.inj eq).2.symm ▸ hj)
  have eq := H.skip hf sub read _ miss
  rw [selected,read_atPair _ _ (mem_extendedInputs.mp hi).1] at eq
  dsimp only at eq
  rw [Function.comp_apply,← active.skip _ miss,returnMap,Function.comp_apply,exterior,← eq,atPair_read]
  rfl

end SymFun.HookRibbon.Circular.Tours.LargeLink
