import StanleyConj.IntegralCirculation
import StanleyConj.WindowDDefs

/-!
# The flow polytope of a triple

This module defines the flow polytope 𝒫_{n,R,s} and the finite set of its
integer points, and proves that 𝒫_{n,R,s} is a compact integral polytope. It is
the first step of the flow computation of the integral Macdonald pairing
G_T = ⟨J_μ J_ν, J_λ⟩_{q,t}. The weights summed over the integer points are
defined in `MacdonaldFlowPieri` and `MacdonaldFlowWeights`.

## The graph

Fix natural numbers n, R and s. The graph has n sources, R intermediate
vertices numbered 0, …, R − 1, and n sinks (`MacdonaldFlow.Vertex`). Its forward
edges (`MacdonaldFlow.Forward`) are

* an edge from each source to each intermediate vertex;
* an edge from each intermediate vertex to each sink;
* two parallel edges, distinguished by a Boolean label, from intermediate vertex
  k to intermediate vertex l for each k < l (`MacdonaldFlow.Internal`);
* for each source j, sink i and level a with 0 ≤ a < s, a direct edge from j to
  i (`MacdonaldFlow.direct`).

The return edges (`MacdonaldFlow.Return`) go from each sink i to each source j.
A real circulation on all edges is feasible (`MacdonaldFlow.Feasible`) if it is
balanced at every vertex and nonnegative, each direct edge has value at most 1
and each return edge has value at most s.

## Main definitions and results

* `MacdonaldFlow.polytope n R s` is 𝒫_{n,R,s}, the projection of the set of
  feasible circulations to the forward edges. A forward vector lies in it if and
  only if some real return table completes it to a feasible circulation
  (`MacdonaldFlow.mem_polytope_iff`).
* `MacdonaldFlow.isCompact_polytope` and `MacdonaldFlow.isIntegralPolytope`:
  𝒫_{n,R,s} is compact and is the convex hull of finitely many integer vectors.
  `MacdonaldFlow.zero_mem` shows that it contains the zero vector, and
  `MacdonaldFlow.polytope_zero_capacity` that it is {0} when s = 0.
* `MacdonaldFlow.mem_latticePoints_iff`: an integer forward vector lies in
  𝒫_{n,R,s} if and only if some integer return table completes it to a feasible
  circulation.
* `MacdonaldFlow.flows n R s` is the finite set of integer points of
  𝒫_{n,R,s}, and `MacdonaldFlow.latticeSum` sums a weight over it. Each integer
  forward vector is counted once, whatever the number of return tables that
  complete it.
* For a triple T = (μ, ν; λ) of Young diagrams (written `μ ν lam` in Lean),
  n is the number of columns of λ that meet λ/ν
  (`MacdonaldFlow.growingColumns`), R := |μ| − μ′₁ is the number of cells of μ
  outside its first column and s := μ′₂ is the length of the second column of
  μ. In Lean R is `μ.size - μ.length` and s is `μ.colLen 1`, since columns are
  numbered from zero. `MacdonaldFlow.triplePolytope μ ν lam` is 𝒫_{n,R,s}, and
  `MacdonaldFlow.triplePolytope_integral` shows that it is a nonempty integral
  polytope for every triple.

The construction makes sense for all n, R and s, including zero, and for every
triple. The formula G_T = E_s · 𝒩_s(T), with the endpoint factor E_s and the
cleared numerator 𝒩_s(T) of `MacdonaldFlowWeights`, writes G_T as a sum over
𝒫_{n,R,s} when μ is nonempty, ν ⊆ λ and |λ| = |μ| + |ν|
(`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum`).
`MacdonaldFlow.macPair_eq_flowPairing` extends it to every triple.
`MacdonaldFlowCuts` describes 𝒫_{n,R,s} by inequalities on the forward edges.

## Sources

The graph, the projection and the count of integer points once each are from
the note `bdd_flow_precedents.md`, §1, Proposition, on the unpushed branch
`codex/bdd-circular-lattice` (commit `18994f9`). The description of 𝒫_{n,R,s}
without return edges is in the note `bdd_flow_examples.md`, §1, Proposition 1,
on the same branch (commit `99aefe1`). The note
`notes/inprogress/macdonald_flow_polytope/three_computations.md`, §2,
describes the graph on this branch. The note `bdd_flow_precedents.md` cites
Fulkerson, *A network-flow feasibility theorem and combinatorial applications*,
Canad. J. Math. 11 (1959), end of §3 and §4, Theorem 3, pp. 445–446, for
integral feasibility of bipartite networks with integral bounds. Lean proves the
integrality used here (`Network.isIntegralPolytope_projection` and
`Network.mem_latticePoints_projection_iff`).
-/

noncomputable section

open Finset EnumerativeCombinatorics UnionCorr.Windowing

namespace MacdonaldFlow

/-- The vertices of the flow graph: n sources, R intermediate vertices
numbered 0, …, R − 1, and n sinks, in that order of summands. -/
abbrev Vertex (n R : ℕ) := Fin n ⊕ Fin R ⊕ Fin n

/-- The internal edges: for each pair k < l of intermediate vertices, two
parallel edges from k to l, distinguished by a Boolean label. -/
abbrev Internal (R : ℕ) := {p : Fin R × Fin R // p.1 < p.2} × Bool

/-- The forward edges: from each source to each intermediate vertex, from each
intermediate vertex to each sink, the internal edges, and for each source j,
sink i and level a < s a direct edge from j to i. -/
abbrev Forward (n R s : ℕ) :=
  (Fin n × Fin R) ⊕ (Fin R × Fin n) ⊕ Internal R ⊕ (Fin n × Fin n × Fin s)

/-- The return edges, one from each sink i to each source j, indexed by the pair
(i, j) in that order. -/
abbrev Return (n : ℕ) := Fin n × Fin n

/-- All edges of the circulation graph: the forward edges and the return
edges. -/
abbrev Edge (n R s : ℕ) := Forward n R s ⊕ Return n

variable {n R s : ℕ}

/-- The direct edge from source j to sink i at level a. -/
def direct (j i : Fin n) (a : Fin s) : Forward n R s :=
  .inr (.inr (.inr (j, i, a)))

/-- The initial and terminal vertex of each edge of the circulation graph. A
return edge goes from a sink to a source, opposite to the direct edges. -/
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

/-- A real function on the edges is a feasible circulation if it is balanced at
every vertex, including the sources and sinks, is nonnegative, has value at
most 1 on each direct edge and has value at most s on each return edge. No
other edge has an upper bound in this definition. `MacdonaldFlow.forward_le`
shows that every forward edge then has value at most n²s. -/
def Feasible (f : Edge n R s → ℝ) : Prop :=
  (graph n R s).Balanced f ∧ (∀ e, 0 ≤ f e) ∧
    (∀ j i a, f (.inl (direct j i a)) ≤ 1) ∧ (∀ r, f (.inr r) ≤ s)

/-- The level of a vertex: 0 for a source, k + 1 for intermediate vertex k, and
R + 1 for a sink. -/
def level : Vertex n R → ℕ
  | .inl _ => 0
  | .inr (.inl k) => k.val + 1
  | .inr (.inr _) => R + 1

/-- Every forward edge goes from a vertex of lower level to a vertex of higher
level. -/
theorem level_lt (e : Forward n R s) :
    level ((graph n R s).src (.inl e)) < level ((graph n R s).dst (.inl e)) := by
  rcases e with ⟨j, k⟩ | ⟨k, i⟩ | ⟨p, b⟩ | ⟨j, i, a⟩
  · exact Nat.zero_lt_succ _
  · exact Nat.succ_lt_succ k.isLt
  · exact Nat.succ_lt_succ p.property
  · exact Nat.zero_lt_succ _

/-- In a feasible circulation the value on each forward edge e is at most the
sum of the values on the return edges. The proof applies conservation to the
set of vertices of level at most that of the initial vertex of e. -/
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

/-- In a feasible circulation the value on each forward edge is at most n²s,
since there are n² return edges, each of value at most s. -/
theorem forward_le {f : Edge n R s → ℝ} (hf : Feasible f) (e : Forward n R s) :
    f (.inl e) ≤ (n : ℝ)^2 * s := by
  refine (le_return_sum hf e).trans ?_
  calc
    _ ≤ ∑ _r : Return n, (s : ℝ) := sum_le_sum fun r _ => hf.2.2.2 r
    _ = _ := by simp [Return, sq]

/-- The upper bounds of the box of circulations: 1 on direct edges, n²s on the
other forward edges and s on return edges. The lower bounds are zero. -/
def capacity : Edge n R s → ℤ
  | .inl (.inr (.inr (.inr _))) => 1
  | .inl _ => (n : ℤ)^2 * s
  | .inr _ => s

/-- A real function on the edges lies in the box of balanced functions with
lower bounds 0 and upper bounds `MacdonaldFlow.capacity` if and only if it is a
feasible circulation. The bound n²s on the forward edges that are not direct
follows from feasibility by `MacdonaldFlow.forward_le`. -/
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

/-- The flow polytope 𝒫_{n,R,s}: the image of the set of feasible circulations
under the projection that forgets the values on the return edges. The definition
uses the box with upper bounds `MacdonaldFlow.capacity`, which has the same
elements as the set of feasible circulations by `MacdonaldFlow.mem_box_iff`. -/
def polytope (n R s : ℕ) : Set (Forward n R s → ℝ) :=
  (graph n R s).projection 0 capacity

/-- A real forward vector x lies in 𝒫_{n,R,s} if and only if there is a real
return table r such that x and r together form a feasible circulation. -/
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

/-- The zero vector lies in 𝒫_{n,R,s} for all n, R and s. -/
theorem zero_mem (n R s : ℕ) : 0 ∈ polytope n R s := by
  have h : Feasible (0 : Edge n R s → ℝ) := by
    refine ⟨fun p => ?_, fun e => le_rfl, fun _ _ _ => zero_le_one, fun _ => Nat.cast_nonneg _⟩
    simp
  exact ⟨0, (mem_box_iff _).mpr h, rfl⟩

/-- If s = 0, then 𝒫_{n,R,0} = {0}. -/
theorem polytope_zero_capacity (n R : ℕ) : polytope n R 0 = {0} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨zero_mem n R 0, ?_⟩
  intro x hx
  obtain ⟨r, hr⟩ := (mem_polytope_iff x).mp hx
  funext e
  apply le_antisymm _ (hr.2.1 (.inl e))
  simpa using forward_le hr e

/-- 𝒫_{n,R,s} is compact. -/
theorem isCompact_polytope (n R s : ℕ) : IsCompact (polytope n R s) :=
  ((graph n R s).isCompact_box 0 capacity).image Network.project.continuous_of_finiteDimensional

/-- For all n, R and s, 𝒫_{n,R,s} is the convex hull of finitely many integer
vectors (`EnumerativeCombinatorics.IsIntegralPolytope`). -/
theorem isIntegralPolytope (n R s : ℕ) : IsIntegralPolytope (polytope n R s) :=
  (graph n R s).isIntegralPolytope_projection 0 capacity

/-- An integer forward vector z lies in 𝒫_{n,R,s} if and only if there is an
integer return table r such that z and r together form a feasible circulation.
Feasibility forces the entries of r to lie between 0 and s. A vector z can have
several such tables. The proof applies
`Network.mem_latticePoints_projection_iff`. -/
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

/-- The finite set of integer points of 𝒫_{n,R,s}. Its elements are integer
forward vectors, so two return tables that complete the same forward vector give
one element. -/
def flows (n R s : ℕ) : Finset (Forward n R s → ℤ) :=
  ((graph n R s).finite_latticePoints_projection 0 capacity).toFinset

/-- An integer forward vector belongs to the finite set of integer points
(`MacdonaldFlow.flows n R s`) if and only if it belongs to the set of integer
points of 𝒫_{n,R,s} (`EnumerativeCombinatorics.latticePoints`). -/
@[simp] theorem mem_flows (z : Forward n R s → ℤ) :
    z ∈ flows n R s ↔ z ∈ latticePoints (polytope n R s) :=
  Set.Finite.mem_toFinset _

/-- The sum of a weight over the integer points of 𝒫_{n,R,s}. Two integer
forward vectors that differ on some forward edge are separate summands, even
when they have the same margins at the sources and sinks. Each forward vector
is counted once, whatever the number of return tables that complete it.
`MacdonaldFlow.sum_by_margins` regroups such a sum by the margins. -/
def latticeSum {M : Type*} [AddCommMonoid M] (weight : (Forward n R s → ℤ) → M) : M :=
  ∑ z ∈ flows n R s, weight z

/-- The number n of columns of λ that meet the skew diagram λ/ν. These columns
index both the sources and the sinks of the flow graph of a triple. -/
def growingColumns (ν lam : YoungDiagram) := (colsOf (skew ν lam)).card

/-- The forward edges of the flow graph of the triple (μ, ν; λ), with n the
number of columns of λ that meet λ/ν (`MacdonaldFlow.growingColumns`),
R = |μ| − μ′₁ and s = μ′₂. Columns are
numbered from zero, so s is `μ.colLen 1`. -/
abbrev TripleForward (μ ν lam : YoungDiagram) :=
  Forward (growingColumns ν lam) (μ.size - μ.length) (μ.colLen 1)

/-- The flow polytope 𝒫_{n,R,s} of the triple (μ, ν; λ), where n is the number of
columns of λ that meet λ/ν, R = |μ| − μ′₁ is the number of cells of μ outside
its first column and s = μ′₂ (`μ.colLen 1`) is the length of its second column.
Only these three numbers enter the polytope. The positions and heights of the
columns of λ/ν enter the weights through the physical nodes X_j and Z_i
(`MacdonaldFlow.Xnode`, `MacdonaldFlow.Znode`). -/
def triplePolytope (μ ν lam : YoungDiagram) : Set (TripleForward μ ν lam → ℝ) :=
  polytope (growingColumns ν lam) (μ.size - μ.length) (μ.colLen 1)

/-- For every triple of Young diagrams, the flow polytope of the triple is
nonempty and is the convex hull of finitely many integer vectors
(`EnumerativeCombinatorics.IsIntegralPolytope`). It contains the zero vector.
The statement has no hypothesis on sizes, containment or the
Littlewood–Richardson coefficient. -/
theorem triplePolytope_integral (μ ν lam : YoungDiagram) :
    (triplePolytope μ ν lam).Nonempty ∧ IsIntegralPolytope (triplePolytope μ ν lam) :=
  ⟨⟨0, zero_mem _ _ _⟩, isIntegralPolytope _ _ _⟩

end MacdonaldFlow
