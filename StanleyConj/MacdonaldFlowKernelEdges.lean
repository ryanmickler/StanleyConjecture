import StanleyConj.MacdonaldFlowKernelWord

/-!
# Edge series of the universal forward graph

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 2 eliminates the intermediate vertices of
the actual flow graph one at a time. This module attaches a power
series to every forward edge, so that the coefficient of T^b is the
weight of flow b on the edge. The series of an edge leaving a source is
evaluated at the letter of that source, so each coefficient includes
the contribution of the edge to the source monomial. Sink degrees are
prescribed separately.

## Notation

Work in ℚ(q,t) with z := t/q, u := t⁻¹, η := 1 − z and
Ω_z(v) := (1 − z v)/(1 − v). The forward graph (`MacdonaldFlow.Forward`)
has n sources, R intermediate positions in order and n sinks. Its edges
are a boundary edge from each source to each position and from each
position to each sink, a type A and a type B edge from each position to
each later position, and s direct edges from each source to each sink,
one for each level p < s. Let x be an alphabet of n source letters.
A word κ is a partition with row lengths κ₁ ≥ … ≥ κ_ℓ. Its rows group
the first |κ| positions into consecutive blocks (`MacdonaldFlow.block`).
Let ℰ be the set of forward edges. The targets (`Target`) are the
positions followed by the sinks. The edge series Q_e (`edgeSeries`),
for e ∈ ℰ, are

    boundary edge from source j          Ω_z(xⱼ T),
    edge from a position to a sink       Ω_z(T),
    type A edge                          Ω_{z⁻¹}(zT) = (1 − T)/(1 − zT),
    type B edge between different blocks Ω_z(uT),
    type B edge inside one block         1,
    direct edge from source j, level p   1 − u^p xⱼ T.

The source letter x(e) of an edge e (`letter`) is xⱼ for a boundary or
direct edge leaving source j and 1 for an edge leaving a position. The
edge weight ε_κ(e, b) (`MacdonaldFlow.edgeWeight`) is the weight of the
value b on the edge e for the word κ. The edges leaving a source or one
of the first k positions form the set ℰ_{<k} (`initial`), and the
outgoing edges of the position a form the set ℰ_a (`row`). For the
origin and target maps of the forward graph, d ⊖_v b is the demand
vector of `MacdonaldFlowKernelPrefix` before the assignment b on the
outgoing edges of v is processed (`earlier`).

## Main results

* `MacdonaldFlow.Kernel.edgeSeries_coeff`: the coefficient of T^k in the
  series Q_e is ε_κ(e, k) x(e)^k, except that it is 0 for a
  direct edge with k > 1.
* `MacdonaldFlow.Kernel.initial_succ` and
  `MacdonaldFlow.Kernel.row_later`: eliminating the positions in order
  adds the outgoing edges of one position at a time,
  ℰ_{<a+1} = ℰ_{<a} ∪ ℰ_a, and these edges end at sinks or at later
  positions.

## Sources

The graph is described in
`notes/inprogress/macdonald_flow_polytope/three_computations.md`, §2.
The edge table is in the note `bdd_kernel_flows.md`, §1, and the series
of the internal edges are the factors (5) in the subsection “Composing
the blocks” of §2 of the same note, on the unpushed branch
`codex/bdd-circular-lattice` (commit `fd31fdf`).
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical

variable {n R s : ℕ}

/-- The targets of the forward graph: the R intermediate positions, in the
left summand, followed by the n sinks, in the right summand. -/
abbrev Target (n R : ℕ) := Fin R ⊕ Fin n

/-- The origin of a forward edge as a target. It is none for an edge
leaving a source, that is, a boundary edge into a position or a direct
edge, and the starting position otherwise. Sources have no conservation
equation. -/
def origin : Forward n R s → Option (Target n R)
  | .inl _ | .inr (.inr (.inr _)) => none
  | .inr (.inl (j,_)) => some (.inl j)
  | .inr (.inr (.inl (p,_))) => some (.inl p.val.1)

/-- The target of a forward edge: an intermediate position or a sink. -/
def target : Forward n R s → Target n R
  | .inl (_,j) => .inl j
  | .inr (.inl (_,i)) => .inr i
  | .inr (.inr (.inl (p,_))) => .inl p.val.2
  | .inr (.inr (.inr (_,i,_))) => .inr i

/-- The set ℰ_{<k} of edges leaving a source or one of the first k
intermediate positions. These are the edges processed after the first k positions
are eliminated. -/
def initial (k : ℕ) : Finset (Forward n R s) :=
  univ.filter fun e => ∀ j, origin e = some (.inl j) → j.val < k

/-- The set ℰ_a of outgoing edges of the intermediate position a: its edges to the
sinks and its type A and type B edges to later positions. -/
def row (a : Fin R) : Finset (Forward n R s) :=
  univ.filter fun e => origin e = some (.inl a)

/-- The series 1 − xT of a direct edge with letter x. Its coefficients are
1, −x and then 0, so a direct edge has capacity one. -/
def binomSeries (x : QQt) : PowerSeries QQt := 1 - C x * X

/-- The source letter of a forward edge: xⱼ for a boundary or direct edge
leaving source j, and 1 for an edge leaving an intermediate position. -/
def letter (x : Fin n → QQt) : Forward n R s → QQt
  | .inl (j,_) | .inr (.inr (.inr (j,_,_))) => x j
  | _ => 1

/-- The series Q_e of a forward edge e for the word κ and the source letters x:
Ω_z(xⱼ T) for the boundary edge from source j, Ω_z(T) for an edge from a
position to a sink, Ω_{z⁻¹}(zT) = (1 − T)/(1 − zT) for a type A edge,
Ω_z(uT) for a type B edge between different blocks of κ, the constant
series 1 for a type B edge inside one block, and 1 − u^p xⱼ T for the
direct edge from source j at level p. The constant series 1 forbids
positive flow, and the linear series imposes capacity one. -/
def edgeSeries (κ : YoungDiagram) (x : Fin n → QQt) : Forward n R s → PowerSeries QQt
  | .inl (j,_) => omegaSeries z (x j)
  | .inr (.inl _) => omegaSeries z 1
  | .inr (.inr (.inl (_,false))) => omegaSeries z⁻¹ z
  | .inr (.inr (.inl (p,true))) =>
      if sameBlock κ p.val.1 p.val.2 then 1 else omegaSeries z u
  | .inr (.inr (.inr (j,_,a))) => binomSeries (u ^ a.val * x j)

/-- The coefficient of T^k in 1 − xT is 1 for k = 0, −x for k = 1 and 0 for
k ≥ 2. -/
theorem binom_coeff (x : QQt) (k : ℕ) :
    coeff k (binomSeries x) = if k = 0 then 1 else if k = 1 then -x else 0 := by
  rw [binomSeries, map_sub, coeff_one, coeff_C_mul, coeff_X]
  split_ifs <;> first | omega | ring

/-- The coefficients of the edge series are the edge weights times the
source monomial. The coefficient of T^k in the series of e is
ε_κ(e, k) · x(e)^k, except that it is 0 if e is a direct edge and k > 1.
The edge weight ε_κ(e, b) is 1 for b = 0. For b > 0 it is η for a
boundary edge, −η z^(b−1) for a type A edge, η u^b for a type B edge
between different blocks, 0 for a type B edge inside a block and −u^p
for a direct edge at level p. -/
theorem edgeSeries_coeff (κ : YoungDiagram) (x : Fin n → QQt) (e : Forward n R s) (k : ℕ) :
    coeff k (edgeSeries κ x e) =
      if ∀ j i a, e = direct j i a → k ≤ 1 then
        edgeWeight κ e (k:ℤ) * (letter x e)^k else 0 := by
  rcases e with ⟨j,b⟩ | ⟨b,i⟩ | ⟨p, j⟩ | ⟨j,i,a⟩
  · simp [edgeSeries, omega_coeff, letter, direct, edgeWeight, eta]
  · simp [edgeSeries, omega_coeff, letter, direct, edgeWeight, eta]
  · cases j
    · simp [edgeSeries, omega_coeff, letter, direct, edgeWeight]
      cases k with
      | zero => simp
      | succ k =>
        simp [pow_succ,eta]
        field_simp [z_ne]
        ring
    · cases k <;> by_cases h : sameBlock κ p.val.1 p.val.2 <;>
        simp [edgeSeries, h, omega_coeff, letter, direct, edgeWeight, eta, coeff_one] <;> omega
  · simp only [edgeSeries, binom_coeff, letter, direct, edgeWeight, Int.natCast_eq_zero]
    have ht : (∀ j' i' a', (j,i,a) = (j',i',a') → k ≤ 1) ↔ k ≤ 1 :=
      ⟨fun h => h j i a rfl,fun h _ _ _ _ => h⟩
    simp only [Sum.inr.injEq, ht]
    rcases k with _|⟨_|k⟩ <;> simp

/-- Every edge series has constant term 1, so an unused edge has weight 1. -/
theorem edgeSeries_zero (κ : YoungDiagram) (x : Fin n → QQt) (e : Forward n R s) :
    coeff 0 (edgeSeries κ x e) = 1 := by simp [edgeSeries_coeff,edgeWeight]

/-- The outgoing edges ℰ_a of position a are disjoint from the set ℰ_{<a} of
edges processed after the first a positions. -/
theorem initial_disjoint (a : Fin R) :
    Disjoint (initial a.val : Finset (Forward n R s)) (row a) := by
  exact disjoint_left.mpr fun _ he hh => lt_irrefl a.val
    ((mem_filter.mp he).2 a (mem_filter.mp hh).2)

/-- Processing position a adds exactly its outgoing edges:
ℰ_{<a+1} = ℰ_{<a} ∪ ℰ_a. -/
theorem initial_succ (a : Fin R) :
    (initial (a.val+1) : Finset (Forward n R s)) = initial a.val ∪ row a := by
  ext e
  simp only [initial, row, mem_filter, mem_union, mem_univ, true_and]
  constructor
  · intro he
    by_cases hh : origin e = some (.inl a)
    · exact Or.inr hh
    left
    intro j hj
    have hn : j.val ≠ a.val := fun h => hh (by rwa [Fin.ext h] at hj)
    have := he j hj
    omega
  · rintro (hh|hh) j hj
    · exact (hh j hj).trans (Nat.lt_succ_self _)
    · obtain rfl := Sum.inl.inj (Option.some.inj (hh.symm.trans hj))
      exact Nat.lt_succ_self _

/-- For every outgoing edge e of position a, no edge in
ℰ_{<a} ∪ ℰ_a starts at the target of e. The target of e is a sink
or a later position. -/
theorem row_later (a : Fin R) (e : Forward n R s) (he : e ∈ row a)
    (j : Forward n R s) (hj : j ∈ initial a.val ∪ row a) : origin j ≠ some (target e) := by
  rw [← initial_succ] at hj
  have hh := (mem_filter.mp hj).2
  have hp := (mem_filter.mp he).2
  rcases e with e | e | ⟨p,b⟩ | e
  · cases hp
  · rcases j with j | j | j | j <;> simp [origin,target]
  · have ha : p.val.1 = a := Sum.inl.inj (Option.some.inj hp)
    intro hn
    have ht := hh p.val.2 hn
    have hk : p.val.1.val < p.val.2.val := p.property
    rw [ha] at hk
    omega
  · cases hp

/-- The demand vector d vanishes at the intermediate positions j < k, that
is, at the positions already eliminated. -/
def PastZero (k : ℕ) (d : Target n R → ℕ) : Prop :=
  ∀ j : Fin R, j.val < k → d (.inl j) = 0

/-- If d vanishes at the positions j < a + 1, then for every assignment b
the demand vector d ⊖_a b vanishes at the positions j < a. -/
theorem PastZero.earlier {a : Fin R} {d : Target n R → ℕ} (hd : PastZero (a.val+1) d)
    (b : Forward n R s → ℕ) : PastZero a.val (earlier target (.inl a) d b) := by
  intro j hj
  have hn : j ≠ a := Fin.ne_of_val_ne hj.ne
  simp [MacdonaldFlow.Kernel.earlier, hd j (Nat.lt_succ_of_lt hj), hn]
end MacdonaldFlow.Kernel
