import StanleyConj.HookRibbonLargeLinkSlots

/-!
# Comparing signs before and after first return

For the cut in GPT Astra 6.3, *Integral mixed differences for every hook by a
shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`, §6,
and *A Boolean interval partition of the residual circular complex*,
`residual_tour.md` at `559f43b`, §§2 and 5 (unpublished), we compare the
first visit in a machine run to the order of the compressed inputs.
The comparison is independent of the connection rule at blank positions.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {p a b : ℕ} {M : Machine (Site p) State} {F : Finset (Site p)}
  {σ : Perm (Slot p)} {z : Slot p} {d : Bool → ℕ → Bool × ℕ}

/-- A machine that reads joined grid words, starting at a specified
slot and applying `d` at the end of each word. -/
structure SlotMachine (M : Machine (Site p) State) (d : Bool → ℕ → Bool × ℕ)
    (z : Slot p) : Prop where
  start : M.start = startAt (readSlot z)
  input_eq : M.input = input p
  move_eq : ∀ F s t l, t < length p → M.step F (s,t,l) = (s,t+1,move F s t l)
  last : ∀ F s i, M.step F (s,length p,i) = startAt (d s i)

/-- The first blank and the physical and blank connections of the
ordinary machine, including either extreme rank. -/
theorem ordinary_machine (a b : ℕ) :
    SlotMachine (grid a b) (connect a b) (false,decide (a = 0),⟨0,by omega⟩) := by
  refine ⟨rfl, rfl, fun F s _ l ht => step_grid F s ht l, ?_⟩
  intro F s i
  have e : siteAt (a+b+1) s (length (a+b+1)) = none := by simp [siteAt]
  simp [Machine.step, grid, input, e]

/-- The residual machine starts at the first blank of the first line. -/
theorem residual_machine (ha : 0 < a) :
    SlotMachine (residualGrid a b) (residualConnect a b) (false,false,⟨0,by omega⟩) := by
  refine ⟨rfl, rfl, Residual.step_grid, ?_⟩
  intro F s i
  have e : siteAt (a+b) s (length (a+b)) = none := by simp [siteAt]
  simp [Machine.step, residualGrid, input, e]

/-- The slot circuit in the compatibility theorem reaches every slot
from every start in a nonnegative number of steps. -/
theorem slot_transitive (cy : σ.IsCycleOn (univ : Finset (Slot p))) :
    Hexagon.Transitive σ := by
  intro u v
  obtain ⟨n,_,eq⟩ := cy.exists_pow_eq (mem_univ u) (mem_univ v)
  exact ⟨n, by simpa [Perm.coe_pow] using eq⟩

namespace SlotMachine

variable (grid : SlotMachine M d z) (read : ReadsSlots d F σ)
include grid read

/-- The machine starts word number `m` at the slot reached by `m`
whole-word transitions. -/
theorem run (m : ℕ) :
    M.run F ((length p + 1) * m) = startAt (readSlot (σ^[m] z)) := by
  induction m with
  | zero => rw [Nat.mul_zero]; exact grid.start
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm (_ * m), Machine.run, Function.iterate_add_apply]
    unfold Machine.run at ih
    rw [ih, Function.iterate_succ_apply' σ, read]
    generalize readSlot (σ^[m] z) = w
    obtain ⟨s,i⟩ := w
    rw [Function.iterate_succ_apply', follow_grid M F (grid.move_eq F) _ _ _ le_rfl, grid.last]

/-- The exact machine time of a visit to a slot input, expressed by
its word number and time in the joined grid. -/
theorem visit (m : ℕ) {t : ℕ} (ht : t ≤ length p) (x : Site p) (c : Bool) :
    M.visit F (t + (length p+1)*m) = some (x,c) ↔
      t = time (localSite x) ∧ readSlot (σ^[m] z) = (side x,entry F x c) := by
  rw [Machine.visit, grid.input_eq, input_iff, Machine.run, Function.iterate_add_apply]
  have hr := grid.run read m
  unfold Machine.run at hr
  rw [hr]
  generalize readSlot (σ^[m] z) = w
  obtain ⟨s,i⟩ := w
  rw [follow_grid M F (grid.move_eq F) _ _ _ ht]
  simp only [port, entry, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,he⟩
    exact ⟨rfl, rfl, (Equiv.eq_symm_apply _).mpr he⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,Equiv.apply_symm_apply _ _⟩

/-- The first of the two compressed inputs to be reached gives the
first contact bit in the full machine run. -/
theorem first {e : Hexagon.Input → Slot p} {π : Slot p → Hexagon.Input}
    {r : Hexagon.Input → Hexagon.Input} {q : Hexagon.Choice}
    (h : Hexagon.Compression e σ π r q) (cy : Hexagon.Transitive σ)
    {x : Site p} {c : Bool} {u v : Hexagon.Input}
    (hu : readSlot (e u) = (side x,entry F x c))
    (hv : readSlot (e v) = (side x,entry F x (!c)))
    (lt : (Hexagon.visits r (π z) q).idxOf u < (Hexagon.visits r (π z) q).idxOf v) :
    M.Negative F x ↔ c = true := by
  classical
  have ex : ∃ n, ∃ b, M.visit F n = some (x,b) := by
    obtain ⟨m, hm⟩ := cy z (e u)
    exact ⟨_, c, (grid.visit read m (time_lt _).le x c).mpr ⟨rfl, by rw [hm, hu]⟩⟩
  obtain ⟨b,hb⟩ := Nat.find_spec ex
  have old (i) (hi : i < Nat.find ex) (b) (he : M.visit F i = some (x,b)) : False :=
    Nat.find_min ex hi ⟨b,he⟩
  have eq : b = c := by
    by_contra ne
    have ebc : b = !c := by cases b <;> cases c <;> first | rfl | exact (ne rfl).elim
    let n := Nat.find ex
    let k := length p+1
    let m := n / k
    have hk : 0 < k := Nat.succ_pos _
    have vv : M.visit F (n % k + k*m) = some (x,!c) := by
      rw [show n % k + k*m = n from Nat.mod_add_div n k, ← ebc]
      exact hb
    obtain ⟨ht,hs⟩ := (grid.visit read m (Nat.le_of_lt_succ (Nat.mod_lt n hk)) x (!c)).mp vv
    obtain ⟨j,hj,hj'⟩ := h.earlier cy lt (read_injective (hs.trans hv.symm))
    have hlt : n % k + k*j < n := by
      have smaller := Nat.mul_lt_mul_of_pos_left hj hk
      have et : n % k + k*m = n := Nat.mod_add_div n k
      omega
    exact old _ hlt c ((grid.visit read j (Nat.le_of_lt_succ (Nat.mod_lt n hk)) x c).mpr
      ⟨ht, by rw [hj',hu]⟩)
  subst b
  exact M.negative_iff_of_first hb old

end SlotMachine

end SymFun.HookRibbon.Circular.Tours.LargeLink
