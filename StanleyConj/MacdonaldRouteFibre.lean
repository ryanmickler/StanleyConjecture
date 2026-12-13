import StanleyConj.MacdonaldFlowWeights

/-!
# Integer fibres of a route in the forward graph

*Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §3, Theorem 3.
Use the actual `Forward n R 0` edges of the polytope construction.
Capacity zero here removes the direct labels. We impose no return
condition, since the wall calculation precedes clearing.

An edge of the route is indexed by its position in the path. Projecting
means forgetting these amounts. The other amounts must be conserved
precisely at the unvisited intermediate positions. The remaining equations
on the path determine successive differences. Subtracting the minimum
gives the unique nonnegative lift with a zero path amount.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

/-- A path with d distinct intermediate positions. The path edges enter
and leave the indicated positions in order. The first edge starts at
a source and the last one ends at a sink, as only the boundary vertices
can be the other endpoints. -/
structure Route (n R d : ℕ) where
  /-- Intermediate positions in path order. -/
  pos : Fin d ↪ Fin R
  /-- The d+1 edges of the path. -/
  edge : Fin (d+1) ↪ Forward n R 0
  /-- The only outgoing route edge at position a is edge a+1. -/
  outgoing : ∀ h k, (graph n R 0).src (.inl (edge h)) = .inr (.inl k) ↔
    ∃ a, pos a = k ∧ h = a.succ
  /-- The only incoming route edge at position a is edge a. -/
  incoming : ∀ h k, (graph n R 0).dst (.inl (edge h)) = .inr (.inl k) ↔
    ∃ a, pos a = k ∧ h = a.castSucc

namespace Route

open Classical

variable {n R d : ℕ} (P : Route n R d)

/-- Integer outflow minus inflow at one intermediate vertex. -/
def excess (f : Flow n R 0) (k : Fin R) : ℤ :=
  (∑ e with (graph n R 0).src (.inl e) = .inr (.inl k), f e) -
   ∑ e with (graph n R 0).dst (.inl e) = .inr (.inl k), f e

/-- The integral balance equation is the original internal conservation
of the forward cone after extension of scalars. -/
theorem conserved_iff (f : Flow n R 0) :
    Conserved (fun e => (f e : ℝ)) ↔ ∀ k, excess f k = 0 := by
  unfold Conserved inflow outflow excess
  simp only [sub_eq_zero]
  exact forall_congr' fun k => by norm_cast

/-- A point in the projected cone. Deleted edges are stored as zero
and all unaffected conservation equations are retained. -/
def Projected (f : Flow n R 0) : Prop :=
  (∀ e, 0 ≤ f e) ∧ (∀ h, f (P.edge h) = 0) ∧
    ∀ k, k ∉ Set.range P.pos → excess f k = 0

/-- Put amounts b on the route in addition to the given vector. -/
def restore (f : Flow n R 0) (b : Fin (d+1) → ℤ) : Flow n R 0 :=
  fun e => f e + ∑ h, if P.edge h = e then b h else 0

/-- No off-route edge changes under restoration. -/
theorem restore_off (f : Flow n R 0) (b : Fin (d+1) → ℤ) (e : Forward n R 0)
    (he : e ∉ Set.range P.edge) : P.restore f b e = f e := by
  have hn (h : Fin (d+1)) : P.edge h ≠ e := fun eq => he ⟨h,eq⟩
  simp [restore, hn]

/-- The incoming or outgoing amount is added once, even with parallel edges. -/
theorem restore_on (f : Flow n R 0) (b : Fin (d+1) → ℤ) (h : Fin (d+1)) :
    P.restore f b (P.edge h) = f (P.edge h) + b h := by
  simp [restore, P.edge.injective.eq_iff]

/-- Separate the extra path amounts in a sum over any group of edges. -/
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

/-- The difference of consecutive route amounts adds to the imbalance. -/
theorem excess_on (f : Flow n R 0) (b : Fin (d+1) → ℤ) (a : Fin d) :
    excess (P.restore f b) (P.pos a) =
      excess f (P.pos a) + b a.succ - b a.castSucc := by
  unfold excess
  rw [P.restore_sum, P.restore_sum]
  simp only [mem_filter, mem_univ, true_and, P.outgoing, P.incoming,
    P.pos.injective.eq_iff, exists_eq_left, sum_ite_eq', ite_true]
  abel

/-- At every unvisited vertex the old balance equation is unchanged. -/
theorem excess_off (f : Flow n R 0) (b : Fin (d+1) → ℤ) (k : Fin R)
    (hk : k ∉ Set.range P.pos) : excess (P.restore f b) k = excess f k := by
  have hn (a : Fin d) : P.pos a ≠ k := fun eq => hk ⟨a,eq⟩
  unfold excess
  rw [P.restore_sum, P.restore_sum]
  simp [P.outgoing, P.incoming, hn]

/-- Signed increments obtained from the other edges, with zero initial
amount. The next amount is the last amount minus the external excess. -/
def offset (f : Flow n R 0) : Fin (d+1) → ℤ :=
  Fin.induction (motive := fun _ => ℤ) 0 (fun a x => x - excess f (P.pos a))

/-- The transition along the path is precisely conservation. -/
theorem offset_succ (f : Flow n R 0) (a : Fin d) :
    P.offset f a.succ = P.offset f a.castSucc - excess f (P.pos a) := by
  unfold offset
  rw [Fin.induction_succ]

/-- Subtract the minimum to obtain the nonnegative lift touching a
coordinate hyperplane. -/
def base (f : Flow n R 0) (h : Fin (d+1)) : ℤ :=
  P.offset f h - univ.inf' univ_nonempty (P.offset f)

/-- These amounts are nonnegative for any choices off the path. -/
theorem base_nonneg (f : Flow n R 0) (h : Fin (d+1)) : 0 ≤ P.base f h :=
  sub_nonneg.mpr (inf'_le (P.offset f) (mem_univ h))

/-- At least one path amount is zero. -/
theorem base_zero (f : Flow n R 0) : ∃ h, P.base f h = 0 := by
  obtain ⟨h, _, hh⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin (d+1))) (P.offset f)
  exact ⟨h, sub_eq_zero.mpr hh.symm⟩

/-- A lift by nonnegative path amounts is feasible precisely when
the affected balances hold and no unaffected balance was lost. -/
def FeasibleLift (f : Flow n R 0) (b : Fin (d+1) → ℤ) : Prop :=
  (∀ h, 0 ≤ b h) ∧ Conserved (fun e => (P.restore f b e : ℝ))

/-- Translating the minimum lift by a nonnegative integer gives a
conserved flow. The proof also works for the zero translate. -/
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

/-- The entire fibre is one integral ray with primitive step one on
each path edge. This includes uniqueness of the translation amount. -/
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

/-- An integral vector with the path entries omitted lifts if and only
if it satisfies all balances off the path. No inequalities at the
visited positions are needed. -/
theorem projection_iff (f : Flow n R 0) (hn : ∀ e, 0 ≤ f e) (hz : ∀ h, f (P.edge h) = 0) :
    P.Projected f ↔ ∃ b, P.FeasibleLift f b := by
  constructor
  · exact fun hf => ⟨_, P.translate_lift hf 0 le_rfl⟩
  · rintro ⟨b, _, hc⟩
    refine ⟨hn, hz, fun k hk => ?_⟩
    rw [← P.excess_off f b k hk]
    exact (conserved_iff _).mp hc k

/-- The lift touching a coordinate hyperplane is unique. -/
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
