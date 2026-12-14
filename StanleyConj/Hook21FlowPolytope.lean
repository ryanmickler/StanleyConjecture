import StanleyConj.MacdonaldFlowWeights

/-!
# A single intermediate vertex and Mickler's bipartite root cone

For the hook (2,1^k), R = s = 1. We use (sink, source) order on the
lattice square and on every pair of margins. The direct mask is a point
of a cube. The through margins are a point of Mickler's cone ∇ₙ.
The only further condition is membership of the *total* margins in the
image of the cube under row and column sums.

**Source.** Mickler, *Macdonald Littlewood-Richardson coefficients via
congruences*, `hidden_structure_2/wall_factorization.tex`, Git blob
`01e14a87271fab179fea2e302f5acce9b64ee76a`, "The configuration",
`eq:cone`. The bounded polytope and its comparison with ∇ₙ are our
deductions. See `notes/inprogress/macdonald_flow_polytope/hook_triangulation.md`.
-/

noncomputable section

open Finset EnumerativeCombinatorics

namespace MacdonaldFlow.Hook

/-- A lattice box (i,j) denotes the direct edge from source j to sink i. -/
abbrev Box (n : ℕ) := Fin n × Fin n

/-- Sink coordinates followed by source coordinates. -/
abbrev Pair (n : ℕ) (A : Type) := (Fin n → A) × (Fin n → A)

variable {n : ℕ} {A : Type}

/-- The row and column sums of a table, in the sum convention for roots. -/
def boundary [AddCommMonoid A] (T : Box n → A) : Pair n A :=
  (fun i => ∑ j, T (i,j), fun j => ∑ i, T (i,j))

/-- The margin map is additive. -/
theorem boundary_add [AddCommMonoid A] (T S : Box n → A) :
    boundary (T + S) = boundary T + boundary S := by
  ext <;> simp [boundary, sum_add_distrib]

/-- The empty table has zero margins. -/
@[simp] theorem boundary_zero [AddCommMonoid A] : boundary (0 : Box n → A) = 0 := by
  ext <;> simp [boundary]

/-- Mickler's cone ∇ₙ in nonnegative balanced coordinates, over ℝ or ℤ. -/
def InCone [AddCommMonoid A] [LE A] (m : Pair n A) : Prop :=
  (∀ i, 0 ≤ m.1 i) ∧ (∀ j, 0 ≤ m.2 j) ∧ ∑ i, m.1 i = ∑ j, m.2 j

/-- The margins of a nonnegative table belong to ∇ₙ. -/
theorem boundary_inCone [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A]
    {T : Box n → A} (ht : ∀ e, 0 ≤ T e) : InCone (boundary T) :=
  by
    simp only [InCone, boundary]
    exact ⟨fun i => sum_nonneg fun j _ => ht (i,j),
      fun j => sum_nonneg fun i _ => ht (i,j), by rw [sum_comm]⟩

/-- The zonotope of totals, the image of the real unit cube. -/
def zonotope (n : ℕ) : Set (Pair n ℝ) :=
  boundary '' Table.tables (Fin n) (Fin n) 1

/-- The product of two standard simplices in the unit slice of ∇ₙ. -/
def rootPolytope (n : ℕ) : Set (Pair n ℝ) :=
  {m | InCone m ∧ ∑ i, m.1 i = 1}

/-- Each of the two margins is independently a probability vector. -/
theorem mickler2026_rootPolytope_eq_product (n : ℕ) :
    rootPolytope n =
      {r : Fin n → ℝ | (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1} ×ˢ
      {c : Fin n → ℝ | (∀ j, 0 ≤ c j) ∧ ∑ j, c j = 1} := by
  ext m
  simp only [rootPolytope, InCone, Set.mem_prod, Set.mem_ofPred_eq]
  grind

/-- There is no pair of strictly increasing positions at R = 1. -/
instance : IsEmpty {p : Fin 1 × Fin 1 // p.1 < p.2} :=
  ⟨fun e => (lt_irrefl _) (Subsingleton.elim e.val.1 e.val.2 ▸ e.property :
    e.val.2 < e.val.2)⟩

instance : IsEmpty (Internal 1) :=
  ⟨fun e => (lt_irrefl _) (Subsingleton.elim e.1.val.1 e.1.val.2 ▸ e.1.property :
    e.1.val.2 < e.1.val.2)⟩

/-- Reorder the forward coordinates as the direct table and through margins. -/
def assemble (P : Box n → A) (m : Pair n A) : Forward n 1 1 → A
  | .inl (j,_) => m.2 j
  | .inr (.inl (_,i)) => m.1 i
  | .inr (.inr (.inl e)) => isEmptyElim e
  | .inr (.inr (.inr (j,i,_))) => P (i,j)

/-- The inverse reordering reads the direct edges and the two boundary lists. -/
def coordinates (n : ℕ) (A : Type) :
    ((Box n → A) × Pair n A) ≃ (Forward n 1 1 → A) where
  toFun p := assemble p.1 p.2
  invFun f := (fun e => f (direct e.2 e.1 0),
    fun i => f (.inr (.inl (0,i))), fun j => f (.inl (j,0)))
  left_inv _ := rfl
  right_inv f := by
    funext e
    rcases e with ⟨j,k⟩ | ⟨k,i⟩ | e | ⟨j,i,k⟩
    · rw [Subsingleton.elim k 0]; rfl
    · rw [Subsingleton.elim k 0]; rfl
    · exact isEmptyElim e
    · rw [Subsingleton.elim k 0]; rfl

/-- The forward margin monomial uses total margins, including the mask. -/
theorem margins_assemble (P : Box n → ℤ) (m : Margins n) :
    margins (assemble P m) = boundary P + m := by
  ext <;> simp only [margins, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type] <;>
    simp [graph, assemble, boundary, add_comm]

/-- The intermediate vertex sends exactly the total of the sink list. -/
theorem throughput_assemble (P : Box n → ℤ) (m : Margins n) (a : Fin 1) :
    throughput (assemble P m) a = ∑ i, m.1 i := by
  rw [Subsingleton.elim a 0]
  (simp only [throughput, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type];
      simp [graph, assemble])

/-- For real coordinates the two margin functions give the same addition. -/
theorem totals_assemble (P : Box n → ℝ) (m : Pair n ℝ) :
    (sinkMargin (assemble P m), sourceMargin (assemble P m)) = boundary P + m := by
  ext <;> simp only [sinkMargin, sourceMargin, inflow, outflow, sum_filter,
    Fintype.sum_sum_type, Fintype.sum_prod_type] <;>
    simp [graph, assemble, boundary, add_comm]

/-- Conservation and the forward edge bounds separate into the cube and ∇ₙ. -/
theorem forward_assemble (P : Box n → ℝ) (m : Pair n ℝ) :
    ForwardConditions (assemble P m) ↔
      P ∈ Table.tables (Fin n) (Fin n) 1 ∧ InCone m := by
  have h : Conserved (assemble P m) ↔ ∑ i, m.1 i = ∑ j, m.2 j := by
    (simp only [Conserved, inflow, outflow, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type];
      simp [graph, assemble])
  rw [ForwardConditions, h]
  constructor
  · rintro ⟨hl,hu,he⟩
    exact ⟨⟨fun e => hl (direct e.2 e.1 0), fun e => hu e.2 e.1 0⟩,
      fun i => hl (.inr (.inl (0,i))), fun j => hl (.inl (j,0)), he⟩
  · rintro ⟨⟨hl,hu⟩,hr,hc,he⟩
    refine ⟨?_, fun j i _ => hu (i,j), he⟩
    rintro (⟨j,k⟩ | ⟨k,i⟩ | e | ⟨j,i,k⟩)
    · exact hc j
    · exact hr i
    · exact isEmptyElim e
    · exact hl (i,j)

/-- The full real polytope in hook coordinates. The witness for the zonotope
is a return table. Only its existence is required. -/
theorem mem_polytope_assemble (P : Box n → ℝ) (m : Pair n ℝ) :
    assemble P m ∈ polytope n 1 1 ↔ P ∈ Table.tables (Fin n) (Fin n) 1 ∧
      InCone m ∧ boundary P + m ∈ zonotope n := by
  rw [mem_polytope_iff, ← totals_assemble]
  simp only [feasible_iff_margins, forward_assemble, Nat.cast_one]
  constructor
  · rintro ⟨t, ⟨hp,hm⟩,ht,hr,hc⟩
    exact ⟨hp,hm,t,ht,Prod.ext hr hc⟩
  · rintro ⟨hp,hm,t,ht,he⟩
    exact ⟨t, ⟨hp,hm⟩, ht, congrArg Prod.fst he, congrArg Prod.snd he⟩

/-- With zero through flow every point of the direct cube is feasible. -/
theorem zero_through (P : Box n → ℝ) :
    assemble P 0 ∈ polytope n 1 1 ↔ P ∈ Table.tables (Fin n) (Fin n) 1 := by
  rw [mem_polytope_assemble, add_zero]
  exact ⟨And.left, fun hp => ⟨hp, by simp [InCone], P,hp,rfl⟩⟩

/-- The face with empty mask is the zonotope of total margins. -/
theorem zero_mask (m : Pair n ℝ) :
    assemble 0 m ∈ polytope n 1 1 ↔ m ∈ zonotope n := by
  rw [mem_polytope_assemble, boundary_zero, zero_add]
  refine ⟨fun h => h.2.2, fun h => ⟨⟨le_rfl, fun _ => zero_le_one⟩, ?_, h⟩⟩
  obtain ⟨t,ht,rfl⟩ := h
  exact boundary_inCone ht.1

/-- With no direct edges, the unit slice is exactly Mickler's root
polytope. The product of the two probability vectors is a return table. -/
theorem unit_slice (m : Pair n ℝ) :
    (assemble 0 m ∈ polytope n 1 1 ∧ ∑ i, m.1 i = 1) ↔ m ∈ rootPolytope n := by
  refine ⟨fun h => ⟨((mem_polytope_assemble _ _).mp h.1).2.1,h.2⟩, ?_⟩
  rintro ⟨⟨hr,hc,he⟩,ht⟩
  have hu := he.symm.trans ht
  refine ⟨(zero_mask m).mpr ⟨fun e => m.1 e.1 * m.2 e.2, ⟨fun e => mul_nonneg
    (hr _) (hc _), fun e => ?_⟩, ?_⟩,ht⟩
  · refine (mul_le_mul_of_nonneg_right
      ((single_le_sum (fun i _ => hr i) (mem_univ _)).trans_eq ht) (hc e.2)).trans ?_
    rw [one_mul]
    exact (single_le_sum (fun j _ => hc j) (mem_univ _)).trans_eq hu
  · ext <;> simp [boundary, ← mul_sum, ← sum_mul, ht, hu]

/-- Real coordinates of an integral margin pair. -/
def realPair (m : Margins n) : Pair n ℝ := (intVec m.1, intVec m.2)

/-- Casting the through margins preserves the cone condition. -/
theorem realPair_inCone (m : Margins n) : InCone (realPair m) ↔ InCone m := by
  simp [InCone, realPair, intVec, ← Int.cast_sum]

/-- Integral and real margin sums agree under scalar extension. -/
theorem realPair_boundary_add (P : Box n → ℤ) (m : Margins n) :
    realPair (boundary P + m) = boundary (intVec P) + realPair m := by
  ext <;> simp [realPair, intVec, boundary]

/-- The exact return condition for an integral pair. By
`MacdonaldFlow.mem_latticePoints_iff` a binary witness then exists. -/
def Attainable (m : Margins n) : Prop := realPair m ∈ zonotope n

/-- Binary mask of a set of boxes. -/
def bits (P : Finset (Box n)) (e : Box n) : ℤ := if e ∈ P then 1 else 0

/-- Binary masks are determined by their entries. -/
theorem bits_injective : Function.Injective (bits (n := n)) := by
  intro P Q h
  ext e
  simpa [bits] using congrArg (fun f => f e = 1) h

/-- The real vector of a binary mask is in the cube. -/
theorem bits_cube (P : Finset (Box n)) :
    intVec (bits P) ∈ Table.tables (Fin n) (Fin n) 1 := by
  constructor <;> intro e <;> simp [intVec, bits] <;> split <;> simp

/-- Every binary mask gives attainable total margins. -/
theorem attainable_bits (P : Finset (Box n)) : Attainable (boundary (bits P)) := by
  refine ⟨_,bits_cube P,?_⟩
  ext <;> simp [realPair, intVec, boundary]

/-- The real vector of the assembled flow is obtained by casting each part. -/
theorem cast_assemble (P : Box n → ℤ) (m : Margins n) :
    intVec (assemble P m) = assemble (intVec P) (realPair m) := by
  funext e
  rcases e with ⟨j,k⟩ | ⟨k,i⟩ | e | ⟨j,i,k⟩
  · rfl
  · rfl
  · exact isEmptyElim e
  · rfl

/-- Integral points in mask and through coordinates. -/
theorem mem_flows_assemble (P : Finset (Box n)) (m : Margins n) :
    assemble (bits P) m ∈ flows n 1 1 ↔
      InCone m ∧ Attainable (boundary (bits P) + m) := by
  rw [mem_flows]
  change intVec _ ∈ polytope _ _ _ ↔ _
  rw [cast_assemble, mem_polytope_assemble, realPair_inCone, Attainable,
    realPair_boundary_add, and_iff_right (bits_cube _)]

/-- Every lattice point has a binary mask and one pair of through margins. -/
theorem exists_assemble {f : Flow n 1 1} (hf : f ∈ flows n 1 1) :
    ∃ P m, assemble (bits P) m = f := by
  obtain ⟨⟨P,m⟩, rfl⟩ := (coordinates n ℤ).surjective f
  rw [mem_flows] at hf
  change intVec (assemble P m) ∈ polytope n 1 1 at hf
  rw [cast_assemble, mem_polytope_assemble] at hf
  refine ⟨univ.filter (fun e => P e = 1), m, ?_⟩
  have hb : bits (univ.filter (fun e => P e = 1)) = P := by
    funext e
    have h := hf.1.1 e
    have h' := hf.1.2 e
    change (0 : ℝ) ≤ (P e : ℝ) at h
    change (P e : ℝ) ≤ 1 at h'
    norm_cast at h h'
    simp only [bits, mem_filter, mem_univ, true_and]
    split <;> omega
  rw [hb]
  rfl

end MacdonaldFlow.Hook
