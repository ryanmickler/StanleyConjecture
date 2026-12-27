import StanleyConj.HookRibbonLargeLinkVisits

/-!
# Compressing all completions of a split face at once

GPT Astra 6.3, *Integral mixed differences for every hook by a shelling
of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`, Theorem 7,
§6, "Two disks", and *A Boolean interval partition of the residual
circular complex*, `residual_tour.md` at `559f43b`, §5 (unpublished).
The cut and exterior are common to all completions. The proofs include
the individual signs of both contacts and the whole six-input orbit,
before any use of cyclic order at the boundary.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {p a b D : ℕ} {X : Finset (Finset (Site p))} {T F : Finset (Site p)}
  {M : Machine (Site p) State} {σ : Perm (Slot p)} {d : Bool → ℕ → Bool × ℕ}
  {z : Slot p} {q : Hexagon.Choice}

/-- Slot data on the face before either switch. The projection counts a
named slot immediately, and the return starts one step after a name. -/
structure ReturnData (X : Finset (Finset (Site p))) (T : Finset (Site p))
    (d : Bool → ℕ → Bool × ℕ) where
  triangle : Triangles X T
  names : Names triangle
  original : Perm (Slot p)
  read : ReadsSlots d T original
  project : Slot p → Hexagon.Input
  hit : Hexagon.Projection names.slot original project

/-- Build the original permutation by undoing both switches in one
completed tour. All slots have a first hit because that tour is cyclic. -/
theorem returnData_exists (B : Triangles X T)
    (onto : ∀ u, ∃ x ∈ vertices X T, B.mark x = u)
    (pure : ∀ F ∈ X, F.card = D) (ht : T.card + 2 = D)
    (cycles : ∀ F ∈ X, ∃ σ, ReadsSlots d F σ ∧ σ.IsCycleOn (univ : Finset (Slot p))) :
    Nonempty (ReturnData X T d) := by
  obtain ⟨N⟩ := B.names onto
  obtain ⟨F,hf,_⟩ := mem_biUnion.mp (N.mem (false,0))
  obtain ⟨hf,hs⟩ := mem_filter.mp hf
  obtain ⟨q,hq⟩ := B.code pure ht hf hs
  obtain ⟨σ,hr,cy⟩ := cycles F hf
  obtain ⟨π,hπ⟩ := Hexagon.projection_exists N.inj (slot_transitive cy)
  refine ⟨⟨B,N,σ * N.switches q,(N.reads hf hs hq).mp hr,π,hπ.transfer ?_⟩⟩
  intro w hw
  rw [Perm.mul_apply,N.switches_out q w hw]

namespace ReturnData

variable (A : ReturnData X T d)

/-- The first return after following the unswitched diameter. -/
def exterior (u : Hexagon.Input) := A.project (A.original (A.names.slot u))

/-- A coded completion has precisely the six-name dynamics. In particular
the compressed cut is `A.project z` even when `z` itself is a switch input. -/
theorem compress (hf : F ∈ X) (hs : T ⊆ F) (hq : A.triangle.Codes F q)
    (hr : ReadsSlots d F σ) :
    Hexagon.Compression A.names.slot σ A.project A.exterior q := by
  have eq := A.read.unique ((A.names.reads hf hs hq).mp hr)
  refine ⟨A.hit.transfer ?_, ?_⟩
  · intro w hw
    rw [eq, Perm.mul_apply, A.names.switches_out _ _ hw]
  · intro u
    have inv : ∀ i j, Hexagon.switch i (Hexagon.switch i j) = j := by decide +kernel
    rw [Hexagon.step, exterior, eq, Perm.mul_apply, A.names.switches_apply]
    simp only [inv]

/-- The compressed orbit for each coded completion reaches every input. -/
theorem circuit (hf : F ∈ X) (hs : T ⊆ F) (hq : A.triangle.Codes F q)
    (hr : ReadsSlots d F σ) (cy : σ.IsCycleOn (univ : Finset (Slot p))) :
    Hexagon.Circuit A.exterior q :=
  (A.compress hf hs hq hr).circuit (slot_transitive cy)

/-- At each of the two switches, positivity in the original tour is
equivalent to visiting the tail before the head in the six-name tour. -/
theorem sign_iff (grid : SlotMachine M d z) (hf : F ∈ X) (hs : T ⊆ F)
    (hq : A.triangle.Codes F q) (hr : ReadsSlots d F σ)
    (cy : σ.IsCycleOn (univ : Finset (Slot p))) (s : Bool) :
    ¬ M.Negative F (A.names.site (s,Hexagon.edge q s)) ↔
      (Hexagon.visits A.exterior (A.project z) q).idxOf (s,Hexagon.edge q s) <
      (Hexagon.visits A.exterior (A.project z) q).idxOf (s,Hexagon.next (Hexagon.edge q s)) := by
  let u : Hexagon.Input := (s,Hexagon.edge q s)
  let v : Hexagon.Input := (s,Hexagon.next (Hexagon.edge q s))
  have hu : readSlot (A.names.slot u) = (side (A.names.site u),entry F (A.names.site u) false) := by
    rw [A.names.side_site, A.names.tail, A.names.contact hf hs hq]
  have hv : readSlot (A.names.slot v) = (side (A.names.site u),entry F (A.names.site u) true) := by
    rw [A.names.side_site, A.names.head, A.names.contact hf hs hq]
  let order := Hexagon.visits A.exterior (A.project z) q
  have comp := A.compress hf hs hq hr
  have trans := slot_transitive cy
  rcases lt_trichotomy (order.idxOf u) (order.idxOf v) with lt | eq | gt
  · have neg := grid.first hr comp trans hu hv lt
    exact iff_of_true (fun h => Bool.noConfusion (neg.mp h)) lt
  · have same := (List.idxOf_inj ((comp.circuit trans).mem (A.project z) u)).mp eq
    exact (A.names.edge_ne _ _ (congrArg A.names.slot same)).elim
  · have neg := grid.first hr comp trans hv hu gt
    exact iff_of_false (fun h => h (neg.mpr rfl)) (not_lt_of_ge gt.le)

/-- Both signs agree simultaneously. No condition on the return other
than the slot rules of the original grid has been used. -/
theorem positive_iff (grid : SlotMachine M d z) (hf : F ∈ X) (hs : T ⊆ F)
    (hq : A.triangle.Codes F q) (hr : ReadsSlots d F σ)
    (cy : σ.IsCycleOn (univ : Finset (Slot p))) :
    M.PositiveOver T F ↔ Hexagon.Positive A.exterior (A.project z) q := by
  have e := A.names.facet_eq hf hs hq
  constructor
  · intro h s
    apply (A.sign_iff grid hf hs hq hr cy s).mp
    apply h.2 _ _ (A.names.outside _)
    rw [e]
    cases s <;> simp [Hexagon.edge]
  · intro h
    refine ⟨hs, ?_⟩
    intro x hx nx
    rw [e,mem_insert,mem_insert] at hx
    rcases hx with rfl | rfl | hxt
    · exact (A.sign_iff grid hf hs hq hr cy true).mpr (h true)
    · exact (A.sign_iff grid hf hs hq hr cy false).mpr (h false)
    · exact (nx hxt).elim

/-- All six repairs occur in one-circuit completions. Each named site
is a vertex, so it belongs to a completion above the face. -/
theorem all_repairs (A : ReturnData X T d) (pure : ∀ F ∈ X, F.card = D)
    (ht : T.card + 2 = D)
    (cycles : ∀ F ∈ X, ∃ σ, ReadsSlots d F σ ∧ σ.IsCycleOn (univ : Finset (Slot p))) :
    Hexagon.AllRepairs A.exterior := by
  intro s i
  obtain ⟨F,hf,hx⟩ := mem_biUnion.mp (A.names.mem (s,i))
  obtain ⟨hf,hs⟩ := mem_filter.mp hf
  obtain ⟨q,hq⟩ := A.triangle.code pure ht hf hs
  obtain ⟨σ,hr,cy⟩ := cycles F hf
  refine ⟨q, ?_, A.circuit hf hs hq hr cy⟩
  have mem := mem_image_of_mem A.triangle.mark hx
  rw [A.names.mark, show (F \ T).image A.triangle.mark = _ from hq] at mem
  cases s <;> simp [Hexagon.edge] at mem ⊢ <;> exact mem.symm

/-- For a split link the actual first-return data furnish the two-disk
presentation as soon as the order reversal is proved. -/
theorem twoDisks (grid : SlotMachine M d z)
    (cycles : ∀ F ∈ X, ∃ σ, ReadsSlots d F σ ∧ σ.IsCycleOn (univ : Finset (Slot p)))
    (order : Hexagon.Annular A.exterior) : Nonempty (TwoDisks M X T) := by
  refine ⟨⟨A.triangle.toBipartite,A.exterior,A.project z,order,?_,?_,?_⟩⟩
  · intro F hf hs q hq
    obtain ⟨σ,hr,cy⟩ := cycles F hf
    exact A.circuit hf hs hq hr cy
  · intro F hf hs q hq u
    obtain ⟨σ,hr,cy⟩ := cycles F hf
    exact (A.circuit hf hs hq hr cy).mem _ u
  · intro F hf pf q hq
    obtain ⟨σ,hr,cy⟩ := cycles F hf
    exact (A.positive_iff grid hf pf.1 hq hr cy).mp pf

end ReturnData

end SymFun.HookRibbon.Circular.Tours.LargeLink
