import StanleyConj.MacdonaldFlowWeights

/-!
# The integral fibres of the projection that forgets a route

This module describes the fibres of the map that forgets the amounts on one route of the
forward graph. Every fibre is a ray with step one along the route and has a unique lift with a
zero amount on some route edge, `MacdonaldFlow.Wall.Route.fibre_iff` and
`MacdonaldFlow.Wall.Route.unique_base`. The wall at a route is studied in
`MacdonaldRouteSeries`, `MacdonaldRouteStar` and `MacdonaldRouteWall`.

**The forward graph.** `MacdonaldFlow.Forward n R 0` is the set of forward edges of the flow
polytope with capacity zero: edges from each of the n sources to each of the R intermediate
positions, from each position to each of the n sinks, and two parallel internal edges from
each position to each later one. Capacity zero removes the direct edges. A flow is an integer
function f on these edges (`MacdonaldFlow.Flow n R 0`). No return table is imposed, since the
wall calculation is done before clearing. The excess of f at a position k,
`MacdonaldFlow.Wall.Route.excess f k`, is its outflow minus its inflow there. A flow is
conserved if its excess is zero at every position (`MacdonaldFlow.Wall.Route.conserved_iff`).

**Routes.** A route `MacdonaldFlow.Wall.Route n R d` is a path from a source through d distinct
positions to a sink, given by its positions in order and its d + 1 edges, such that the only
route edge leaving the a-th position is edge a + 1 and the only route edge entering it is
edge a. A flow f lies in the projected cone of the route (`MacdonaldFlow.Wall.Route.Projected`)
if it is nonnegative, vanishes on the route edges and has zero excess at every position the
route does not visit. For amounts b = (b_h) on the route edges, the restored flow
(`MacdonaldFlow.Wall.Route.restore f b`) adds b_h to the h-th route edge. A lift b of f is
feasible (`MacdonaldFlow.Wall.Route.FeasibleLift`) if b ≥ 0 and the restored flow is conserved.
The least lift b_f (`MacdonaldFlow.Wall.Route.base f`) is obtained by solving the balance
equations along the route and subtracting the minimum.

**Main results.**

* `MacdonaldFlow.Wall.Route.projection_iff`: a nonnegative flow vanishing on the route has a
  feasible lift if and only if it lies in the projected cone. No inequality is needed at the
  visited positions.
* `MacdonaldFlow.Wall.Route.fibre_iff`: for f in the projected cone, b is a feasible lift if
  and only if b_h = (b_f)_h + ℓ on every route edge h for a unique integer ℓ ≥ 0.
* `MacdonaldFlow.Wall.Route.unique_base`: b_f is the unique feasible lift with a zero amount on
  some route edge.

**Sources.** Theorem 3 in §3 of the note *Wall factorization on a single route triangulation*,
`bdd_route_walls.md`, on the unpushed branch `codex/bdd-circular-lattice` (commit `b0e09dd`).
On this branch the subsection "The signed star on the forward graph" of §3, "Wall
restrictions", in `notes/inprogress/macdonald_flow_polytope/construction_record.md` records the
Lean results.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

/-- A route through d distinct intermediate positions of the forward graph with capacity zero. It
consists of an injective list of positions in path order and an injective list of d + 1
forward edges, such that the route edges leaving the a-th position are exactly edge a + 1 and
those entering it are exactly edge a. The first edge then starts at a source and the last
ends at a sink. -/
structure Route (n R d : ℕ) where
  /-- Intermediate positions in path order. -/
  pos : Fin d ↪ Fin R
  /-- The d+1 edges of the path. -/
  edge : Fin (d+1) ↪ Forward n R 0
  /-- A route edge leaves an intermediate position k exactly when k is the a-th position and
  the edge is edge a + 1. -/
  outgoing : ∀ h k, (graph n R 0).src (.inl (edge h)) = .inr (.inl k) ↔
    ∃ a, pos a = k ∧ h = a.succ
  /-- A route edge enters an intermediate position k exactly when k is the a-th position and
  the edge is edge a. -/
  incoming : ∀ h k, (graph n R 0).dst (.inl (edge h)) = .inr (.inl k) ↔
    ∃ a, pos a = k ∧ h = a.castSucc

namespace Route

open Classical

variable {n R d : ℕ} (P : Route n R d)

/-- The excess of an integer flow f at the intermediate position k: the total of f on the edges
leaving k minus the total on the edges entering k. -/
def excess (f : Flow n R 0) (k : Fin R) : ℤ :=
  (∑ e with (graph n R 0).src (.inl e) = .inr (.inl k), f e) -
   ∑ e with (graph n R 0).dst (.inl e) = .inr (.inl k), f e

/-- An integer flow is conserved, as a real forward vector, if and only if its excess is zero at
every intermediate position. -/
theorem conserved_iff (f : Flow n R 0) :
    Conserved (fun e => (f e : ℝ)) ↔ ∀ k, excess f k = 0 := by
  unfold Conserved inflow outflow excess
  simp only [sub_eq_zero]
  exact forall_congr' fun k => by norm_cast

/-- The integer flow f lies in the projected cone of the route: it is nonnegative, it is zero on
the route edges, and its excess is zero at every intermediate position not visited by the
route. -/
def Projected (f : Flow n R 0) : Prop :=
  (∀ e, 0 ≤ f e) ∧ (∀ h, f (P.edge h) = 0) ∧
    ∀ k, k ∉ Set.range P.pos → excess f k = 0

/-- The restored flow obtained from f by adding the amount b_h on the h-th route edge. -/
def restore (f : Flow n R 0) (b : Fin (d+1) → ℤ) : Flow n R 0 :=
  fun e => f e + ∑ h, if P.edge h = e then b h else 0

/-- Restoration does not change f on edges outside the route. -/
theorem restore_off (f : Flow n R 0) (b : Fin (d+1) → ℤ) (e : Forward n R 0)
    (he : e ∉ Set.range P.edge) : P.restore f b e = f e := by
  have hn (h : Fin (d+1)) : P.edge h ≠ e := fun eq => he ⟨h,eq⟩
  simp [restore, hn]

/-- On the h-th route edge, restoration adds b_h to f. The route edges are distinct, so each
amount is added once. -/
theorem restore_on (f : Flow n R 0) (b : Fin (d+1) → ℤ) (h : Fin (d+1)) :
    P.restore f b (P.edge h) = f (P.edge h) + b h := by
  simp [restore, P.edge.injective.eq_iff]

/-- For any set T of edges, the total of the restored flow on T is the total of f on T plus the
sum of b_h over the route edges h in T. -/
theorem restore_sum (f : Flow n R 0) (b : Fin (d+1) → ℤ) (T : Finset (Forward n R 0)) :
    ∑ e ∈ T, P.restore f b e =
      (∑ e ∈ T, f e) + ∑ h, if P.edge h ∈ T then b h else 0 := by
  simp only [restore, sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  by_cases he : P.edge h ∈ T
  · rw [sum_eq_single_of_mem (P.edge h) he, ite_eq_left he, ite_eq_left rfl]
    exact fun e _ hne => ite_eq_right (Ne.symm hne)
  · rw [ite_eq_right he]
    refine sum_eq_zero fun e he' => ite_eq_right ?_
    rintro rfl
    exact he he'

/-- At the a-th visited position, the excess of the restored flow is the excess of f plus
b(a + 1) − b(a), the difference of the amounts on the outgoing and incoming route edges. -/
theorem excess_on (f : Flow n R 0) (b : Fin (d+1) → ℤ) (a : Fin d) :
    excess (P.restore f b) (P.pos a) =
      excess f (P.pos a) + b a.succ - b a.castSucc := by
  unfold excess
  rw [P.restore_sum, P.restore_sum]
  simp only [mem_filter, mem_univ, true_and, P.outgoing, P.incoming,
    P.pos.injective.eq_iff, exists_eq_left, sum_ite_eq', ite_true]
  abel

/-- At an intermediate position not visited by the route, restoration does not change the
excess. -/
theorem excess_off (f : Flow n R 0) (b : Fin (d+1) → ℤ) (k : Fin R)
    (hk : k ∉ Set.range P.pos) : excess (P.restore f b) k = excess f k := by
  have hn (a : Fin d) : P.pos a ≠ k := fun eq => hk ⟨a,eq⟩
  unfold excess
  rw [P.restore_sum, P.restore_sum]
  simp [P.outgoing, P.incoming, hn]

/-- The solution of the balance equations along the route with initial amount zero: the amount on
edge 0 is 0, and the amount on edge a + 1 is the amount on edge a minus the excess of f at the
a-th visited position. -/
def offset (f : Flow n R 0) : Fin (d+1) → ℤ :=
  Fin.induction (motive := fun _ => ℤ) 0 (fun a x => x - excess f (P.pos a))

/-- The offset on edge a + 1 is the offset on edge a minus the excess of f at the a-th visited
position. -/
theorem offset_succ (f : Flow n R 0) (a : Fin d) :
    P.offset f a.succ = P.offset f a.castSucc - excess f (P.pos a) := by
  unfold offset
  rw [Fin.induction_succ]

/-- The least lift b_f of f: the offset minus its minimum over the route edges. -/
def base (f : Flow n R 0) (h : Fin (d+1)) : ℤ :=
  P.offset f h - univ.inf' univ_nonempty (P.offset f)

/-- The least lift is nonnegative on every route edge, for any flow f. -/
theorem base_nonneg (f : Flow n R 0) (h : Fin (d+1)) : 0 ≤ P.base f h :=
  sub_nonneg.mpr (inf'_le (P.offset f) (mem_univ h))

/-- The least lift is zero on at least one route edge. -/
theorem base_zero (f : Flow n R 0) : ∃ h, P.base f h = 0 := by
  obtain ⟨h, _, hh⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin (d+1))) (P.offset f)
  exact ⟨h, sub_eq_zero.mpr hh.symm⟩

/-- The amounts b form a feasible lift of f: they are nonnegative and the restored flow is
conserved. -/
def FeasibleLift (f : Flow n R 0) (b : Fin (d+1) → ℤ) : Prop :=
  (∀ h, 0 ≤ b h) ∧ Conserved (fun e => (P.restore f b e : ℝ))

/-- If f lies in the projected cone and ℓ ≥ 0 is an integer, then b_f + ℓ, the least lift plus ℓ
on every route edge, is a feasible lift of f. -/
theorem translate_lift {f : Flow n R 0} (hf : P.Projected f) (t : ℤ) (ht : 0 ≤ t) :
    P.FeasibleLift f (fun h => P.base f h + t) := by
  refine ⟨fun h => add_nonneg (P.base_nonneg f h) ht, (conserved_iff _).mpr ?_⟩
  intro k
  by_cases hk : k ∈ Set.range P.pos
  · obtain ⟨a,rfl⟩ := hk
    rw [P.excess_on]
    unfold base
    rw [P.offset_succ]
    abel
  · rw [P.excess_off _ _ _ hk, hf.2.2 _ hk]

/-- The fibre of the projection is a ray with step one on every route edge. If f lies in the
projected cone, then b is a feasible lift of f if and only if there is a unique integer ℓ ≥ 0
with b_h = (b_f)_h + ℓ for every route edge h, where b_f is the least lift. -/
theorem fibre_iff {f : Flow n R 0} (hf : P.Projected f) (b : Fin (d+1) → ℤ) :
    P.FeasibleLift f b ↔ ∃! t : ℤ, 0 ≤ t ∧ ∀ h, b h = P.base f h + t := by
  constructor
  · rintro ⟨hn, hc⟩
    have hbal := (conserved_iff _).mp hc
    let t := b 0 - P.base f 0
    have heq (h : Fin (d+1)) : b h = P.base f h + t := by
      induction h using Fin.induction with
      | zero => unfold t; abel
      | succ a ih =>
        have ha := hbal (P.pos a)
        rw [P.excess_on] at ha
        unfold base at ih ⊢
        rw [P.offset_succ]
        omega
    obtain ⟨h,hh⟩ := P.base_zero f
    have ht : 0 ≤ t := by simpa only [heq h, hh, zero_add] using hn h
    exact ⟨t, ⟨ht, heq⟩, fun t' ht' => add_left_cancel ((ht'.2 h).symm.trans (heq h))⟩
  · rintro ⟨t, ⟨ht, hb⟩, _⟩
    rw [funext hb]
    exact P.translate_lift hf t ht

/-- Let f be a nonnegative integer flow that is zero on the route edges. Then f lies in the
projected cone if and only if it has a feasible lift. The balance equations at the visited
positions are solved by the lift, so they impose no condition on f. -/
theorem projection_iff (f : Flow n R 0) (hn : ∀ e, 0 ≤ f e) (hz : ∀ h, f (P.edge h) = 0) :
    P.Projected f ↔ ∃ b, P.FeasibleLift f b := by
  constructor
  · exact fun hf => ⟨_, P.translate_lift hf 0 le_rfl⟩
  · rintro ⟨b, _, hc⟩
    refine ⟨hn, hz, fun k hk => ?_⟩
    rw [← P.excess_off f b k hk]
    exact (conserved_iff _).mp hc k

/-- If f lies in the projected cone, the least lift b_f is the unique feasible lift with a zero
amount on some route edge. -/
theorem unique_base {f : Flow n R 0} (hf : P.Projected f) :
    ∃! b, P.FeasibleLift f b ∧ ∃ h, b h = 0 := by
  refine ⟨P.base f, ⟨by simpa using P.translate_lift hf 0 le_rfl, P.base_zero f⟩, ?_⟩
  rintro b ⟨hb, h, hh⟩
  obtain ⟨t, ⟨ht, heq⟩, _⟩ := (P.fibre_iff hf b).mp hb
  have h0 := P.base_nonneg f h
  have ht0 : t = 0 := by have := heq h; omega
  ext r
  rw [heq, ht0, add_zero]

end Route

end MacdonaldFlow.Wall
