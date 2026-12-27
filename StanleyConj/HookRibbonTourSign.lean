import StanleyConj.HookRibbonTourPriority
import StanleyConj.HookRibbonLargeLinkVisits
import StanleyConj.HookRibbonToursLabels

/-!
# Tour signs from priority comparisons on a line

In §6 of `mixed_hook_tours.md` at `6a9e64d`, the visit order is
fixed separately for each pair of labels. We use the actual slot
circuit with its prescribed start. The priority of an input is the
number of whole words read before the tour first enters that input.
This construction applies to both reconnection rules, including the
residual one of `residual_tour.md` at `559f43b`, §§2 and 5.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Tours.LargeLink Equiv Finset

variable {n a b : ℕ} {F G : Finset (Site (n+1))} {P : Finset (LSite (n+1))}
  {s : Bool} {σ : Perm (Slot (n+1))} {w : Slot (n+1)} {d : Bool → ℕ → Bool × ℕ}
  {π : Fin (n+1+n+1) ↪ ℕ} {M : Machine (Site (n+1)) State}

/-- The priority assigned to a name on line s is the least step
in the slot circuit at which the tour enters that name. -/
def VisitOrder (σ : Perm (Slot (n+1))) (w : Slot (n+1)) (s : Bool)
    (π : Fin (n+1+n+1) ↪ ℕ) : Prop :=
  ∀ i, IsLeast {k : ℕ | readSlot (σ^[k] w) = (s,i.val)} (π i)

/-- A single slot circuit gives an injective priority order on each
line, independently of how its matching label is realized. -/
theorem exists_visitOrder (cy : σ.IsCycleOn (univ : Finset (Slot (n+1))))
    (w : Slot (n+1)) (s : Bool) : ∃ π, VisitOrder σ w s π := by
  classical
  have ex (i : Fin (n+1+n+1)) : ∃ k, readSlot (σ^[k] w) = (s,i.val) := by
    obtain ⟨z,hz⟩ := exists_read (p := n+1) s (i := i.val) (by omega)
    obtain ⟨k,hk⟩ := slot_transitive cy w z
    exact ⟨k,by rw [hk,hz]⟩
  have inj : Function.Injective (fun i => Nat.find (ex i)) := by
    intro i j e
    have h := Nat.find_spec (ex i)
    change Nat.find (ex i) = Nat.find (ex j) at e
    rw [e,Nat.find_spec (ex j)] at h
    exact Fin.ext (Prod.mk.inj h.symm).2
  exact ⟨⟨_,inj⟩,fun i => ⟨Nat.find_spec (ex i),fun _ e => Nat.find_min' (ex i) e⟩⟩

/-- The input of a line computed on its isolated grid is its entry
in the full tour. The opposite support affects the visit order. -/
theorem incoming_val (F : Finset (Site (n+1))) (s : Bool) (z : LSite (n+1)) (b : Bool) :
    (incoming (lineSupport F s) z b).val = entry F (lineSite s z) b := by
  have hs : side (lineSite s z) = s := by cases s <;> rfl
  have hz : localSite (lineSite s z) = z := by cases s <;> rfl
  unfold incoming entry
  simp only [port,hs,hz]
  rw [pos_support F]
  rfl

/-- The first visit to a port occurs at its time within the line
plus the number of complete words preceding the incoming name.
The final reconnection uses one extra machine step per word. -/
theorem VisitOrder.first (ord : VisitOrder σ w s π) (m : SlotMachine M d w)
    (read : ReadsSlots d F σ) (z : LSite (n+1)) (b : Bool) :
    IsLeast {k | M.visit F k = some (lineSite s z,b)}
      (time z + (length (n+1)+1) * π (incoming (lineSupport F s) z b)) := by
  have hs : side (lineSite s z) = s := by cases s <;> rfl
  have hz : localSite (lineSite s z) = z := by cases s <;> rfl
  have visit (k t : ℕ) (ht : t ≤ length (n+1)) :
      M.visit F (t + (length (n+1)+1)*k) = some (lineSite s z,b) ↔
      t = time z ∧ readSlot (σ^[k] w) = (s,(incoming (lineSupport F s) z b).val) := by
    rw [m.visit read k ht,hs,hz,incoming_val]
  constructor
  · exact (visit _ _ (time_lt z).le).mpr ⟨rfl,(ord _).1⟩
  · intro k hk
    let l := length (n+1)+1
    change M.visit F k = some (lineSite s z,b) at hk
    rw [← Nat.mod_add_div k l] at hk
    obtain ⟨e,h⟩ := (visit (k/l) (k%l) (Nat.le_of_lt_succ (Nat.mod_lt k (Nat.succ_pos _)))).mp hk
    have le := Nat.mul_le_mul_left l ((ord _).2 (show k/l ∈ _ from h))
    exact (Nat.add_le_add e.ge le).trans (Nat.mod_add_div k l).le

/-- **Signs are first-visit comparisons.** The tour sees the lower
port first exactly when the two incoming names increase in the slot
priority order. -/
theorem VisitOrder.sign (ord : VisitOrder σ w s π) (m : SlotMachine M d w)
    (read : ReadsSlots d F σ) (z : LSite (n+1)) :
    ¬ M.Negative F (lineSite s z) ↔
      π (incoming (lineSupport F s) z false) < π (incoming (lineSupport F s) z true) := by
  have l := ord.first m read z false
  have r := ord.first m read z true
  constructor
  · intro pos
    by_contra! h
    have le := Nat.add_le_add_left (Nat.mul_le_mul_left (length (n+1)+1) h) (time z)
    exact pos ⟨_,r.1,fun _ hi he => hi.not_ge (le.trans (l.2 he))⟩
  · rintro lt ⟨k,v,first⟩
    have h := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt (Nat.succ_pos (length (n+1))))
      (time z)
    exact first _ (lt_of_lt_of_le h (r.2 v)) l.1

end SymFun.HookRibbon.Circular.Connected
