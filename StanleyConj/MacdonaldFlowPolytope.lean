import StanleyConj.IntegralCirculation
import StanleyConj.WindowDDefs

/-!
# The projected flow polytope for a Macdonald triple

**Sources.** *A bounded polytope for the Macdonald pairing and its precedents*,
`notes/bdd_flow_precedents.md` at `18994f9`, §1, and *Checking the projected
polytope and computing Macdonald pairings*, `notes/bdd_flow_examples.md` at
`99aefe1`, §1, specify the universal graph in row notation.

For the triple (μ, ν, λ), n counts the columns of λ/ν, R counts cells of μ
outside its first column and s is the length of its second column. The
pairing formula assumes μ nonempty, ν contained in λ and |λ| = |μ| + |ν|.
The graph and integrality results make sense for every n, R, s, including
zero. All forward labels are retained, even when a word has zero weight on
some flows. Only the return edges are forgotten.

`mem_latticePoints_iff` explains why the return table certifies feasibility
without contributing a multiplicity. `MacdonaldFlowCuts` eliminates that
table by inequalities. On the same projected lattice points, `MacdonaldFlowPieri`
records Pieri chains and `MacdonaldFlowWeights` assigns the edge and block
weights. The latter sum gives the cleared numerator. See
`MacdonaldFlow.macPair_eq_flowPairing` for the pairing with the endpoint
factor and the conventions at empty or incompatible inputs.
-/

noncomputable section

open Finset EnumerativeCombinatorics UnionCorr.Windowing

namespace MacdonaldFlow

/-- The labelled sources, intermediate vertices in order, and labelled sinks. -/
abbrev Vertex (n R : ℕ) := Fin n ⊕ Fin R ⊕ Fin n

/-- The two parallel edges between any pair of intermediate positions in
strictly increasing order. The Boolean label distinguishes the two types. -/
abbrev Internal (R : ℕ) := {p : Fin R × Fin R // p.1 < p.2} × Bool

/-- Forward edges from sources to intermediate positions, from there to sinks,
between positions, and directly from source to sink. Direct edges have s labels. -/
abbrev Forward (n R s : ℕ) :=
  (Fin n × Fin R) ⊕ (Fin R × Fin n) ⊕ Internal R ⊕ (Fin n × Fin n × Fin s)

/-- Return entries (i,j) are indexed by sink i and source j, in that order. -/
abbrev Return (n : ℕ) := Fin n × Fin n

/-- The full circulation graph includes one return edge per sink-source pair. -/
abbrev Edge (n R s : ℕ) := Forward n R s ⊕ Return n

variable {n R s : ℕ}

/-- The direct edge with source j, sink i and clearing label a. -/
def direct (j i : Fin n) (a : Fin s) : Forward n R s :=
  .inr (.inr (.inr (j, i, a)))

/-- Endpoints of the universal graph. A return edge goes from a sink to a
source, in the opposite direction to the corresponding direct edges. -/
def graph (n R s : ℕ) : Network (Edge n R s) (Vertex n R) where
  src
    | .inl (.inl (j, _)) => .inl j
    | .inl (.inr (.inl (k, _))) => .inr (.inl k)
    | .inl (.inr (.inr (.inl (p, _)))) => .inr (.inl p.val.1)
    | .inl (.inr (.inr (.inr (j, _, _)))) => .inl j
    | .inr (i, _) => .inr (.inr i)
  dst
    | .inl (.inl (_, k)) => .inr (.inl k)
    | .inl (.inr (.inl (_, i))) => .inr (.inr i)
    | .inl (.inr (.inr (.inl (p, _)))) => .inr (.inl p.val.2)
    | .inl (.inr (.inr (.inr (_, i, _)))) => .inr (.inr i)
    | .inr (_, j) => .inl j

/-- A real circulation is feasible if all edge values are nonnegative,
each direct level has capacity one and each sink-to-source return edge
has capacity s. Conservation includes the source and sink vertices.
The intermediate edges need no extra bound here. The layer cuts in
`forward_le` bound each of them by the total return capacity n²s. -/
def Feasible (f : Edge n R s → ℝ) : Prop :=
  (graph n R s).Balanced f ∧ (∀ e, 0 ≤ f e) ∧
    (∀ j i a, f (.inl (direct j i a)) ≤ 1) ∧ (∀ r, f (.inr r) ≤ s)

/-- Order the forward graph by levels 0, 1 through R, and R+1. -/
def level : Vertex n R → ℕ
  | .inl _ => 0
  | .inr (.inl k) => k.val + 1
  | .inr (.inr _) => R + 1

/-- Every forward edge strictly increases the level. -/
theorem level_lt (e : Forward n R s) :
    level ((graph n R s).src (.inl e)) < level ((graph n R s).dst (.inl e)) := by
  rcases e with ⟨j, k⟩ | ⟨k, i⟩ | ⟨p, b⟩ | ⟨j, i, a⟩
  · exact Nat.zero_lt_succ _
  · exact Nat.succ_lt_succ k.isLt
  · exact Nat.succ_lt_succ p.property
  · exact Nat.zero_lt_succ _

/-- A cut immediately after the initial vertex of e counts e positively.
Every other forward edge contributes nonnegatively and all returns cross
backwards. Hence each forward flow is at most the total return flow. -/
theorem le_return_sum {f : Edge n R s → ℝ} (hf : Feasible f) (e : Forward n R s) :
    f (.inl e) ≤ ∑ r, f (.inr r) := by
  let G := graph n R s
  let k := level (G.src (.inl e))
  have hk : k < R + 1 := by
    apply lt_of_lt_of_le (level_lt e)
    generalize G.dst (.inl e) = v
    rcases v with j | i | j
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ i.isLt.le
    · exact le_rfl
  let p (v : Vertex n R) : ℝ := if level v ≤ k then 1 else 0
  let d (a : Forward n R s) := p (G.src (.inl a)) - p (G.dst (.inl a))
  have he : d e = 1 := by
    have h : ¬ level (G.dst (.inl e)) ≤ k := not_le.mpr (level_lt e)
    simp [d, p, h, show level (G.src (.inl e)) ≤ k from le_rfl]
  have hd (a : Forward n R s) : 0 ≤ d a := by
    have h : level (G.src (.inl a)) < level (G.dst (.inl a)) := level_lt a
    unfold d p
    split_ifs <;> norm_num
    omega
  have hr (r : Return n) : p (G.src (.inr r)) - p (G.dst (.inr r)) = -1 := by
    rcases r with ⟨i, j⟩
    simp [p, G, graph, level, not_le.mpr hk]
  have h := hf.1 p
  rw [Fintype.sum_sum_type] at h
  change ∑ a, f (.inl a) * d a +
    ∑ r, f (.inr r) * (p (G.src (.inr r)) - p (G.dst (.inr r))) = 0 at h
  simp only [hr, mul_neg, mul_one, sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at h
  rw [← h]
  simpa only [he, mul_one] using
    (single_le_sum (f := fun a => f (.inl a) * d a)
      (fun a _ => mul_nonneg (hf.2.1 _) (hd a)) (mem_univ e))

/-- The n² return edges, each of capacity s, give a redundant finite bound
on every forward edge, including edges between intermediate vertices. -/
theorem forward_le {f : Edge n R s → ℝ} (hf : Feasible f) (e : Forward n R s) :
    f (.inl e) ≤ (n : ℝ)^2 * s := by
  refine (le_return_sum hf e).trans ?_
  calc
    _ ≤ ∑ _r : Return n, (s : ℝ) := sum_le_sum fun r _ => hf.2.2.2 r
    _ = _ := by simp [Return, sq]

/-- Capacities for the finite circulation box. All lower bounds are zero. -/
def capacity : Edge n R s → ℤ
  | .inl (.inr (.inr (.inr _))) => 1
  | .inl _ => (n : ℤ)^2 * s
  | .inr _ => s

/-- The finite box imposes precisely the original circulation conditions. -/
theorem mem_box_iff (f : Edge n R s → ℝ) :
    f ∈ (graph n R s).box 0 capacity ↔ Feasible f := by
  constructor
  · rintro ⟨⟨hl, hu⟩, hb⟩
    refine ⟨hb, ?_, ?_, ?_⟩
    · intro e
      simpa [intVec] using hl e
    · intro j i a
      simpa [intVec, capacity, direct] using hu (.inl (direct j i a))
    · intro r
      simpa [intVec, capacity] using hu (.inr r)
  · intro hf
    refine ⟨⟨fun e => by simpa [intVec] using hf.2.1 e, ?_⟩, hf.1⟩
    rintro (e | r)
    · have h := forward_le hf e
      rcases e with a | b | c | ⟨j, i, a⟩
      · simpa [intVec, capacity] using h
      · simpa [intVec, capacity] using h
      · simpa [intVec, capacity] using h
      · simpa [intVec, capacity, direct] using hf.2.2.1 j i a
    · simpa [intVec, capacity] using hf.2.2.2 r

/-- The projected flow polytope 𝒫(n,R,s) retains all forward edge values
and forgets the return table. There are n sources, n sinks, R ordered
intermediate positions and s binary direct levels per source-sink pair.
The box in the definition bounds every edge. `mem_box_iff` proves that
the added upper bounds on the intermediate edges impose no new constraints. -/
def polytope (n R s : ℕ) : Set (Forward n R s → ℝ) :=
  (graph n R s).projection 0 capacity

/-- A forward flow belongs to 𝒫 precisely when a real return table completes
it to a feasible circulation in the original graph. -/
theorem mem_polytope_iff (x : Forward n R s → ℝ) :
    x ∈ polytope n R s ↔ ∃ r : Return n → ℝ, Feasible (Sum.elim x r) := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun a => f (.inr a), ?_⟩
    have he : Sum.elim (Network.project f) (fun a => f (.inr a)) = f := by
      funext i
      cases i <;> rfl
    rw [he]
    exact (mem_box_iff f).mp hf
  · rintro ⟨r, hr⟩
    exact ⟨Sum.elim x r, (mem_box_iff _).mpr hr, rfl⟩

/-- The zero circulation shows that 𝒫 is nonempty even when there are no
intermediate positions or no direct edges. -/
theorem zero_mem (n R s : ℕ) : 0 ∈ polytope n R s := by
  have h : Feasible (0 : Edge n R s → ℝ) := by
    refine ⟨fun p => ?_, fun e => le_rfl, fun _ _ _ => zero_le_one, fun _ => Nat.cast_nonneg _⟩
    simp
  exact ⟨0, (mem_box_iff _).mpr h, rfl⟩

/-- If the return capacity vanishes, all forward coordinates vanish too. -/
theorem polytope_zero_capacity (n R : ℕ) : polytope n R 0 = {0} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨zero_mem n R 0, ?_⟩
  intro x hx
  obtain ⟨r, hr⟩ := (mem_polytope_iff x).mp hx
  funext e
  apply le_antisymm _ (hr.2.1 (.inl e))
  simpa using forward_le hr e

/-- The projected Macdonald graph gives a compact polytope. -/
theorem isCompact_polytope (n R s : ℕ) : IsCompact (polytope n R s) :=
  ((graph n R s).isCompact_box 0 capacity).image Network.project.continuous_of_finiteDimensional

/-- The projected Macdonald polytope is the convex hull of finitely many
integer forward flows for every choice of the three graph parameters. -/
theorem isIntegralPolytope (n R s : ℕ) : IsIntegralPolytope (polytope n R s) :=
  (graph n R s).isIntegralPolytope_projection 0 capacity

/-- A forward integer vector belongs to 𝒫(n,R,s) exactly when a return
table with integer entries between 0 and s completes it to a circulation.
An integer projection can have several completions. Fixing the forward
coordinates and applying `Network.mem_latticePoints_projection_iff`
proves existence of at least one. `flows` counts the projection once. -/
theorem mem_latticePoints_iff (z : Forward n R s → ℤ) :
    z ∈ latticePoints (polytope n R s) ↔
      ∃ r : Return n → ℤ, Feasible (intVec (Sum.elim z r)) := by
  rw [polytope, Network.mem_latticePoints_projection_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun a => f (.inr a), ?_⟩
    have he : Sum.elim (fun i => f (.inl i)) (fun a => f (.inr a)) = f := by
      funext i
      cases i <;> rfl
    rw [he]
    exact (mem_box_iff _).mp hf
  · rintro ⟨r, hr⟩
    exact ⟨Sum.elim z r, (mem_box_iff _).mpr hr, rfl⟩

/-- The finite index set for the weighted sum contains forward vectors only.
Different return tables completing the same vector give a single index. -/
def flows (n R s : ℕ) : Finset (Forward n R s → ℤ) :=
  ((graph n R s).finite_latticePoints_projection 0 capacity).toFinset

/-- Membership in the finite index set agrees with the Axiom Math lattice
points of the projected polytope. -/
@[simp] theorem mem_flows (z : Forward n R s → ℤ) :
    z ∈ flows n R s ↔ z ∈ latticePoints (polytope n R s) :=
  Set.Finite.mem_toFinset _

/-- Sum the given weight over integral forward vectors in 𝒫(n,R,s).
Two vectors with the same boundary margins are distinct summands
if they differ on any forward edge. Two return tables completing one
vector give a single summand. Use `MacdonaldFlow.sum_by_margins` to
regroup a sum that includes the boundary monomial. -/
def latticeSum {M : Type*} [AddCommMonoid M] (weight : (Forward n R s → ℤ) → M) : M :=
  ∑ z ∈ flows n R s, weight z

/-- The number of columns that meet λ/ν. These index both lists of endpoints. -/
def growingColumns (ν lam : YoungDiagram) := (colsOf (skew ν lam)).card

/-- The forward coordinates of the triple (μ, ν, λ) in row notation. The
library numbers columns from zero, so μ.colLen 1 is the second column length. -/
abbrev TripleForward (μ ν lam : YoungDiagram) :=
  Forward (growingColumns ν lam) (μ.size - μ.length) (μ.colLen 1)

/-- The flow polytope for (μ,ν;λ) uses n columns meeting λ ∖ ν, the
R = |μ| − ℓ(μ) cells outside the first column as intermediate positions,
and s = μ′₂ direct levels. In Lean the second column is `μ.colLen 1`.
Only these three integers enter the graph. The physical column numbers
and heights reappear in `MacdonaldFlow.Xnode` and `MacdonaldFlow.Znode`. -/
def triplePolytope (μ ν lam : YoungDiagram) : Set (TripleForward μ ν lam → ℝ) :=
  polytope (growingColumns ν lam) (μ.size - μ.length) (μ.colLen 1)

/-- For every triple of Young diagrams, the projected flow polytope is
nonempty and is the convex hull of a finite set of lattice points
in the sense of EnumerativeCombinatorics §4.6.2. The zero circulation
gives a point even if s or n vanishes. No size, containment or
Littlewood–Richardson support assumption enters the construction. -/
theorem triplePolytope_integral (μ ν lam : YoungDiagram) :
    (triplePolytope μ ν lam).Nonempty ∧ IsIntegralPolytope (triplePolytope μ ν lam) :=
  ⟨⟨0, zero_mem _ _ _⟩, isIntegralPolytope _ _ _⟩

end MacdonaldFlow
