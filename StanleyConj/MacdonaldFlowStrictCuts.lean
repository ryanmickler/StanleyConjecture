import StanleyConj.MacdonaldFlowCuts

/-!
# Flows at the intermediate vertices and strict cut inequalities

This module collects the computations on the flow network of `MacdonaldFlowPolytope` that the
facet theorem (`MacdonaldFlowFacets`) and the codegree theorem (`MacdonaldFlowCodegree`) share.

## Flow formulas

For a real forward vector x and an intermediate vertex t, `MacdonaldFlow.outflow_mid` and
`MacdonaldFlow.inflow_mid` write the total value of x leaving and entering t as the sum over the
boundary edges at t plus the sum over the internal edges at t. `MacdonaldFlow.sinkMargin_eq` and
`MacdonaldFlow.sourceMargin_eq` write the margins r_i(x) and c_j(x) as the sum over the boundary
edges plus the sum over the direct edges at the sink or source. The margins and the balance at
the intermediate vertices are linear in x, and `MacdonaldFlow.Conserved.sum_mul` sums the balance
conditions against a function φ on the intermediate vertices.

## Internal edges

The internal edges are the pairs t < u of intermediate vertices, each taken twice.
`MacdonaldFlow.card_internal` counts R(R − 1) of them, and `MacdonaldFlow.card_internal_out` and
`MacdonaldFlow.card_internal_in` count 2(R − 1 − t) leaving and 2t entering the intermediate
vertex t (numbered from zero).

## Strict cut inequalities

Write the cut value of x at a set A of sinks and a set B of sources as
`MacdonaldFlow.cutValue x A B` := ∑_{i ∈ A} r_i(x) − ∑_{j ∈ B} c_j(x). For a real n × n table
y with row sums r and column sums c,

  ∑_{i ∈ A} r_i − ∑_{j ∈ B} c_j = ∑_{i ∈ A, j ∉ B} y_ij − ∑_{i ∉ A, j ∈ B} y_ij

(`MacdonaldFlow.Table.sum_row_sub_sum_col`). If every entry of y lies in [0, K], the cut value is
at most K·|A|·(n − |B|), and it is strictly smaller as soon as some entry in A × Bᶜ is below K or
some entry in Aᶜ × B is positive (`MacdonaldFlow.Table.cut_lt_of_exists`). In particular every
cut other than (∅, ∅) and (all sinks, all sources) is strict when every entry lies strictly
between 0 and K (`MacdonaldFlow.Table.cut_lt_of_forall`). Two tables with prescribed margins
are used: r_i c_j / ∑_j c_j for positive margins (`MacdonaldFlow.Table.exists_mem_Ioo_of_pos`)
and (r_i + c_j)/n − (∑_i r_i)/n² for any margins with equal totals
(`MacdonaldFlow.Table.row_additive` and `MacdonaldFlow.Table.col_additive`).

## Sources

These are elementary computations for the facet and codegree theorems of
`notes/flow_polytope/facets_and_codegree.md`, found on 18 December 2026 from the data of
`notes/inprogress/macdonald_flow_polytope/ehrhart_conjectures.md` on the branch
`copilot/flow-polytope-ehrhart` (commit `07f28f4`). The cut identity is the one proved privately
in `MacdonaldReturnTable`.
-/

noncomputable section

open Finset EnumerativeCombinatorics

namespace MacdonaldFlow

variable {n R s : ℕ}

set_option synthInstance.maxSize 1024 in
/-- Equality of forward edges is decidable. Instance search needs a larger size limit to assemble
this instance from the summands of `MacdonaldFlow.Forward` when n, R and s are variables. -/
instance instDecidableEqForward : DecidableEq (Forward n R s) := inferInstance

/-! ### Flow formulas -/

/-- The total value of a forward vector leaving the intermediate vertex t is its total on the
boundary edges from t to the sinks plus its total on the internal edges that start at t. -/
theorem outflow_mid (x : Forward n R s → ℝ) (t : Fin R) :
    outflow x (.inr (.inl t)) = ∑ i, x (.inr (.inl (t, i))) +
      ∑ p : Internal R, if p.1.1.1 = t then x (.inr (.inr (.inl p))) else 0 := by
  unfold outflow
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [graph, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp

/-- The total value of a forward vector entering the intermediate vertex t is its total on the
boundary edges from the sources to t plus its total on the internal edges that end at t. -/
theorem inflow_mid (x : Forward n R s → ℝ) (t : Fin R) :
    inflow x (.inr (.inl t)) = ∑ j, x (.inl (j, t)) +
      ∑ p : Internal R, if p.1.1.2 = t then x (.inr (.inr (.inl p))) else 0 := by
  unfold inflow
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [graph, Fintype.sum_prod_type]

/-- The sink margin r_i(x) is the total of x on the boundary edges ending at sink i plus its
total on the direct edges ending at sink i. -/
theorem sinkMargin_eq (x : Forward n R s → ℝ) (i : Fin n) :
    sinkMargin x i = ∑ t, x (.inr (.inl (t, i))) + ∑ j, ∑ a, x (direct j i a) := by
  unfold sinkMargin inflow
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [graph, Fintype.sum_prod_type, direct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp

/-- The source margin c_j(x) is the total of x on the boundary edges starting at source j plus
its total on the direct edges starting at source j. -/
theorem sourceMargin_eq (x : Forward n R s → ℝ) (j : Fin n) :
    sourceMargin x j = ∑ t, x (.inl (j, t)) + ∑ i, ∑ a, x (direct j i a) := by
  unfold sourceMargin outflow
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [graph, Fintype.sum_prod_type, direct]
  congr 1
  · rw [Finset.sum_comm]; simp
  · rw [Finset.sum_comm]; simp [Finset.sum_comm (γ := Fin n)]

/-- A forward vector is conserved exactly when, at every intermediate vertex t, its total on the
edges leaving t equals its total on the edges entering t, written out over the boundary and the
internal edges at t. -/
theorem conserved_iff (x : Forward n R s → ℝ) : Conserved x ↔ ∀ t : Fin R,
    ∑ i, x (.inr (.inl (t, i))) +
        ∑ p : Internal R, (if p.1.1.1 = t then x (.inr (.inr (.inl p))) else 0) =
      ∑ j, x (.inl (j, t)) +
        ∑ p : Internal R, (if p.1.1.2 = t then x (.inr (.inr (.inl p))) else 0) := by
  simp only [Conserved, outflow_mid, inflow_mid]

/-! ### Linearity -/

/-- The outflow at a vertex is additive in the forward vector. -/
@[simp] theorem outflow_add (x y : Forward n R s → ℝ) (v : Vertex n R) :
    outflow (x + y) v = outflow x v + outflow y v := by
  simp [outflow, sum_add_distrib]

/-- The inflow at a vertex is additive in the forward vector. -/
@[simp] theorem inflow_add (x y : Forward n R s → ℝ) (v : Vertex n R) :
    inflow (x + y) v = inflow x v + inflow y v := by
  simp [inflow, sum_add_distrib]

/-- The outflow at a vertex is homogeneous in the forward vector. -/
@[simp] theorem outflow_smul (c : ℝ) (x : Forward n R s → ℝ) (v : Vertex n R) :
    outflow (c • x) v = c * outflow x v := by
  simp [outflow, mul_sum]

/-- The inflow at a vertex is homogeneous in the forward vector. -/
@[simp] theorem inflow_smul (c : ℝ) (x : Forward n R s → ℝ) (v : Vertex n R) :
    inflow (c • x) v = c * inflow x v := by
  simp [inflow, mul_sum]

/-- The outflow at a vertex of a difference of forward vectors is the difference of the
outflows. -/
@[simp] theorem outflow_sub (x y : Forward n R s → ℝ) (v : Vertex n R) :
    outflow (x - y) v = outflow x v - outflow y v := by
  simp [outflow, sum_sub_distrib]

/-- The inflow at a vertex of a difference of forward vectors is the difference of the
inflows. -/
@[simp] theorem inflow_sub (x y : Forward n R s → ℝ) (v : Vertex n R) :
    inflow (x - y) v = inflow x v - inflow y v := by
  simp [inflow, sum_sub_distrib]

/-- The sink margins are additive in the forward vector. -/
@[simp] theorem sinkMargin_add (x y : Forward n R s → ℝ) (i : Fin n) :
    sinkMargin (x + y) i = sinkMargin x i + sinkMargin y i := inflow_add x y _

/-- The source margins are additive in the forward vector. -/
@[simp] theorem sourceMargin_add (x y : Forward n R s → ℝ) (j : Fin n) :
    sourceMargin (x + y) j = sourceMargin x j + sourceMargin y j := outflow_add x y _

/-- The sink margins are homogeneous in the forward vector. -/
@[simp] theorem sinkMargin_smul (c : ℝ) (x : Forward n R s → ℝ) (i : Fin n) :
    sinkMargin (c • x) i = c * sinkMargin x i := inflow_smul c x _

/-- The source margins are homogeneous in the forward vector. -/
@[simp] theorem sourceMargin_smul (c : ℝ) (x : Forward n R s → ℝ) (j : Fin n) :
    sourceMargin (c • x) j = c * sourceMargin x j := outflow_smul c x _

/-- The sink margins of a difference of forward vectors are the differences of the sink
margins. -/
@[simp] theorem sinkMargin_sub (x y : Forward n R s → ℝ) (i : Fin n) :
    sinkMargin (x - y) i = sinkMargin x i - sinkMargin y i := inflow_sub x y _

/-- The source margins of a difference of forward vectors are the differences of the source
margins. -/
@[simp] theorem sourceMargin_sub (x y : Forward n R s → ℝ) (j : Fin n) :
    sourceMargin (x - y) j = sourceMargin x j - sourceMargin y j := outflow_sub x y _

/-- The sum of two conserved forward vectors is conserved. -/
theorem Conserved.add {x y : Forward n R s → ℝ} (hx : Conserved x) (hy : Conserved y) :
    Conserved (x + y) := fun t => by simp [hx t, hy t]

/-- A real multiple of a conserved forward vector is conserved. -/
theorem Conserved.smul {x : Forward n R s → ℝ} (hx : Conserved x) (c : ℝ) :
    Conserved (c • x) := fun t => by simp [hx t]

/-- The difference of two conserved forward vectors is conserved. -/
theorem Conserved.sub {x y : Forward n R s → ℝ} (hx : Conserved x) (hy : Conserved y) :
    Conserved (x - y) := fun t => by simp [hx t, hy t]

/-- A forward vector that is zero on every edge into or out of an intermediate vertex is
conserved; for example any vector supported on the direct edges. -/
theorem conserved_of_eq_zero {x : Forward n R s → ℝ}
    (h₁ : ∀ j t, x (.inl (j, t)) = 0) (h₂ : ∀ t i, x (.inr (.inl (t, i))) = 0)
    (h₃ : ∀ p, x (.inr (.inr (.inl p))) = 0) : Conserved x := by
  rw [conserved_iff]
  intro t
  simp [h₁, h₂, h₃]

/-! ### Single edges -/

/-- The total value of the indicator vector of a forward edge e leaving a vertex v is 1 if e
starts at v and 0 otherwise. -/
theorem outflow_single (e : Forward n R s) (v : Vertex n R) :
    outflow (Pi.single e 1) v = if (graph n R s).src (.inl e) = v then 1 else 0 := by
  rw [outflow, Finset.sum_pi_single']
  simp

/-- The total value of the indicator vector of a forward edge e entering a vertex v is 1 if e
ends at v and 0 otherwise. -/
theorem inflow_single (e : Forward n R s) (v : Vertex n R) :
    inflow (Pi.single e 1) v = if (graph n R s).dst (.inl e) = v then 1 else 0 := by
  rw [inflow, Finset.sum_pi_single']
  simp

/-- For a nonnegative forward vector x, the value on an edge ending at sink i is at most the sink
margin r_i(x). -/
theorem le_sinkMargin {x : Forward n R s → ℝ} (hx : ∀ e, 0 ≤ x e) {e : Forward n R s} {i : Fin n}
    (he : (graph n R s).dst (.inl e) = .inr (.inr i)) : x e ≤ sinkMargin x i :=
  single_le_sum (fun e' _ => hx e') (mem_filter.mpr ⟨mem_univ _, he⟩)

/-- For a nonnegative forward vector, the value on an edge starting at source j is at most the
source margin c_j(x). -/
theorem le_sourceMargin {x : Forward n R s → ℝ} (hx : ∀ e, 0 ≤ x e) {e : Forward n R s}
    {j : Fin n} (he : (graph n R s).src (.inl e) = .inl j) : x e ≤ sourceMargin x j :=
  single_le_sum (fun e' _ => hx e') (mem_filter.mpr ⟨mem_univ _, he⟩)

/-- The margins of a nonnegative forward vector are nonnegative. -/
theorem sinkMargin_nonneg {x : Forward n R s → ℝ} (hx : ∀ e, 0 ≤ x e) (i : Fin n) :
    0 ≤ sinkMargin x i := sum_nonneg fun e _ => hx e

/-- The margins of a nonnegative forward vector are nonnegative. -/
theorem sourceMargin_nonneg {x : Forward n R s → ℝ} (hx : ∀ e, 0 ≤ x e) (j : Fin n) :
    0 ≤ sourceMargin x j := sum_nonneg fun e _ => hx e

/-! ### Summing the balance conditions -/

/-- Sum the balance conditions of a conserved forward vector x against weights φ_t on the
intermediate vertices. The total of x weighted by φ at the end of the boundary edges from the
sources and of the internal edges equals the total weighted by φ at the start of the boundary
edges to the sinks and of the internal edges. -/
theorem Conserved.sum_mul {x : Forward n R s → ℝ} (hx : Conserved x) (φ : Fin R → ℝ) :
    ∑ j, ∑ t, x (.inl (j, t)) * φ t + ∑ p : Internal R, x (.inr (.inr (.inl p))) * φ p.1.1.2 =
      ∑ t, ∑ i, x (.inr (.inl (t, i))) * φ t +
        ∑ p : Internal R, x (.inr (.inr (.inl p))) * φ p.1.1.1 := by
  have h := congrArg (fun g : Fin R → ℝ => ∑ t, φ t * g t)
    (funext fun t => ((conserved_iff x).mp hx t).symm)
  simp only [mul_add, sum_add_distrib, mul_sum] at h
  have e₁ : ∀ g : Internal R → ℝ, (∑ t, ∑ p : Internal R, φ t * (if p.1.1.2 = t then g p else 0)) =
      ∑ p : Internal R, g p * φ p.1.1.2 := by
    intro g
    rw [Finset.sum_comm]
    refine sum_congr rfl fun p _ => ?_
    simp [mul_comm]
  have e₂ : ∀ g : Internal R → ℝ, (∑ t, ∑ p : Internal R, φ t * (if p.1.1.1 = t then g p else 0)) =
      ∑ p : Internal R, g p * φ p.1.1.1 := by
    intro g
    rw [Finset.sum_comm]
    refine sum_congr rfl fun p _ => ?_
    simp [mul_comm]
  rw [e₁, e₂] at h
  rw [Finset.sum_comm (s := univ) (t := univ) (f := fun j t => x (.inl (j, t)) * φ t)]
  simpa [mul_comm] using h

/-! ### Internal edges -/

/-- A sum over the internal edges of a function of the two ends p.1 < p.2 is the sum over all
pairs t < u of twice the value at (t, u), since each pair carries two internal edges. -/
theorem sum_internal {M : Type*} [AddCommMonoid M] (f : Fin R → Fin R → M) :
    ∑ p : Internal R, f p.1.1.1 p.1.1.2 = ∑ t, ∑ u, if t < u then 2 • f t u else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ← two_nsmul]
  rw [← Finset.sum_subtype (univ.filter fun p : Fin R × Fin R => p.1 < p.2) (by simp)
    (fun p => 2 • f p.1 p.2), sum_filter, Fintype.sum_prod_type]

/-- There are R(R − 1) internal edges: two for each pair t < u of intermediate vertices. -/
theorem card_internal (R : ℕ) : Fintype.card (Internal R) = R * (R - 1) := by
  rw [Fintype.card_eq_sum_ones, sum_internal (fun _ _ => (1 : ℕ))]
  have h (t : Fin R) : (∑ u : Fin R, if t < u then 2 • 1 else 0) = 2 * (R - 1 - t) := by
    rw [← sum_filter, sum_const, filter_lt_eq_Ioi, Fin.card_Ioi]
    simp [mul_comm]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun t => 2 * (R - 1 - t)) R, ← mul_sum,
    sum_range_reflect (fun t => t) R, mul_comm, sum_range_id_mul_two]

/-- The intermediate vertex t (numbered from zero) is the start of 2(R − 1 − t) internal
edges. -/
theorem card_internal_out (t : Fin R) :
    #{p : Internal R | p.1.1.1 = t} = 2 * (R - 1 - t) := by
  rw [card_filter, sum_internal (fun a _ => if a = t then 1 else 0)]
  rw [Finset.sum_eq_single t]
  · simp only [ite_true]
    rw [← sum_filter, sum_const, filter_lt_eq_Ioi, Fin.card_Ioi]
    simp [mul_comm]
  · intro a _ ha
    simp [ha]
  · simp

/-- The intermediate vertex t (numbered from zero) is the end of 2t internal edges. -/
theorem card_internal_in (t : Fin R) :
    #{p : Internal R | p.1.1.2 = t} = 2 * t := by
  rw [card_filter, sum_internal (fun _ b => if b = t then 1 else 0), Finset.sum_comm]
  rw [Finset.sum_eq_single t]
  · simp only [ite_true]
    rw [← sum_filter, sum_const, filter_gt_eq_Iio, Fin.card_Iio]
    simp [mul_comm]
  · intro a _ ha
    simp [ha]
  · simp

/-! ### Cut values -/

/-- The cut value ∑_{i ∈ A} r_i(x) − ∑_{j ∈ B} c_j(x) of a forward vector x at a set A of sinks
and a set B of sources. The cut inequality `Table.Cuts` bounds it by s·|A|·(n − |B|). -/
def cutValue (x : Forward n R s → ℝ) (A B : Finset (Fin n)) : ℝ :=
  ∑ i ∈ A, sinkMargin x i - ∑ j ∈ B, sourceMargin x j

namespace Table

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- For any table f and sets A of rows and B of columns, the sum of the row sums over A minus the
sum of the column sums over B equals the total of f on A × Bᶜ minus its total on Aᶜ × B. -/
theorem sum_row_sub_sum_col (f : I × J → ℝ) (A : Finset I) (B : Finset J) :
    ∑ i ∈ A, row f i - ∑ j ∈ B, col f j =
      ∑ i ∈ A, ∑ j ∈ Bᶜ, f (i, j) - ∑ i ∈ Aᶜ, ∑ j ∈ B, f (i, j) := by
  have h₁ : ∑ i ∈ A, row f i =
      ∑ i ∈ A, ∑ j ∈ B, f (i, j) + ∑ i ∈ A, ∑ j ∈ Bᶜ, f (i, j) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_add_sum_compl B _).symm
  have h₂ : ∑ j ∈ B, col f j =
      ∑ i ∈ A, ∑ j ∈ B, f (i, j) + ∑ i ∈ Aᶜ, ∑ j ∈ B, f (i, j) := by
    rw [sum_add_sum_compl, sum_comm]
    rfl
  rw [h₁, h₂]
  ring

omit [Fintype I] [DecidableEq I] in
/-- The constant K summed over the rectangle A × Bᶜ equals K · |A| · (|J| − |B|). -/
theorem sum_rect (K : ℝ) (A : Finset I) (B : Finset J) :
    ∑ _i ∈ A, ∑ _j ∈ Bᶜ, K = K * A.card * (Fintype.card J - (B.card : ℝ)) := by
  simp only [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ B)]
  ring

/-- Let every entry of the table f lie in [0, K]. If some entry in A × Bᶜ is below K, or some
entry in Aᶜ × B is positive, then the margins of f satisfy the cut inequality for (A, B)
strictly: ∑_{i ∈ A} rowᵢ(f) − ∑_{j ∈ B} col_j(f) < K · |A| · (|J| − |B|). -/
theorem cut_lt_of_exists {f : I × J → ℝ} {K : ℝ} (hf : ∀ p, 0 ≤ f p ∧ f p ≤ K)
    (A : Finset I) (B : Finset J)
    (h : (∃ i ∈ A, ∃ j ∉ B, f (i, j) < K) ∨ (∃ i ∉ A, ∃ j ∈ B, 0 < f (i, j))) :
    ∑ i ∈ A, row f i - ∑ j ∈ B, col f j < K * A.card * (Fintype.card J - (B.card : ℝ)) := by
  rw [sum_row_sub_sum_col, ← sum_rect]
  have h₁ : ∑ i ∈ A, ∑ j ∈ Bᶜ, f (i, j) ≤ ∑ _i ∈ A, ∑ _j ∈ Bᶜ, K :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => (hf _).2
  have h₂ : 0 ≤ ∑ i ∈ Aᶜ, ∑ j ∈ B, f (i, j) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => (hf _).1
  rcases h with ⟨i, hi, j, hj, hlt⟩ | ⟨i, hi, j, hj, hpos⟩
  · have : ∑ i ∈ A, ∑ j ∈ Bᶜ, f (i, j) < ∑ _i ∈ A, ∑ _j ∈ Bᶜ, K :=
      sum_lt_sum (fun i _ => sum_le_sum fun j _ => (hf _).2)
        ⟨i, hi, sum_lt_sum (fun j _ => (hf _).2) ⟨j, mem_compl.mpr hj, hlt⟩⟩
    linarith
  · have : 0 < ∑ i ∈ Aᶜ, ∑ j ∈ B, f (i, j) :=
      sum_pos' (fun i _ => sum_nonneg fun j _ => (hf _).1)
        ⟨i, mem_compl.mpr hi, sum_pos' (fun j _ => (hf _).1) ⟨j, hj, hpos⟩⟩
    linarith

/-- Let every entry of the table f lie strictly between 0 and K, with nonempty row and column
sets. Then the margins of f satisfy every cut inequality other than those for (∅, ∅) and
(all rows, all columns) strictly. -/
theorem cut_lt_of_forall [Nonempty I] [Nonempty J] {f : I × J → ℝ} {K : ℝ}
    (hf : ∀ p, 0 < f p ∧ f p < K) (A : Finset I) (B : Finset J)
    (h₀ : ¬(A = ∅ ∧ B = ∅)) (h₁ : ¬(A = univ ∧ B = univ)) :
    ∑ i ∈ A, row f i - ∑ j ∈ B, col f j < K * A.card * (Fintype.card J - (B.card : ℝ)) := by
  apply cut_lt_of_exists (fun p => ⟨(hf p).1.le, (hf p).2.le⟩)
  by_cases hA : A.Nonempty
  · obtain ⟨i, hi⟩ := hA
    by_cases hB : B = univ
    · subst hB
      have hA' : A ≠ univ := fun h => h₁ ⟨h, rfl⟩
      obtain ⟨i', hi'⟩ : ∃ i', i' ∉ A := by
        by_contra! h
        exact hA' (eq_univ_of_forall h)
      obtain ⟨j⟩ := ‹Nonempty J›
      exact Or.inr ⟨i', hi', j, mem_univ j, (hf _).1⟩
    · obtain ⟨j, hj⟩ : ∃ j, j ∉ B := by
        by_contra! h
        exact hB (eq_univ_of_forall h)
      exact Or.inl ⟨i, hi, j, hj, (hf _).2⟩
  · rw [not_nonempty_iff_eq_empty] at hA
    subst hA
    have hB : B.Nonempty := nonempty_iff_ne_empty.mpr fun h => h₀ ⟨rfl, h⟩
    obtain ⟨j, hj⟩ := hB
    obtain ⟨i⟩ := ‹Nonempty I›
    exact Or.inr ⟨i, notMem_empty i, j, hj, (hf _).1⟩

omit [DecidableEq I] [DecidableEq J] in
/-- Positive row sums r and column sums c with the same total are the margins of the table
r_i c_j / ∑_j c_j, whose entries are positive. If every r_i is below K, every entry is below K. -/
theorem exists_mem_Ioo_of_pos [Nonempty I] {r : I → ℝ} {c : J → ℝ} (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) (hsum : ∑ i, r i = ∑ j, c j) {K : ℝ} (hK : ∀ i, r i < K) :
    ∃ f : I × J → ℝ, (∀ p, 0 < f p ∧ f p < K) ∧ row f = r ∧ col f = c := by
  have hT : 0 < ∑ j, c j := hsum ▸ sum_pos (fun i _ => hr i) univ_nonempty
  refine ⟨fun p => r p.1 * c p.2 / ∑ j, c j, fun p => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact div_pos (mul_pos (hr _) (hc _)) hT
  · rw [div_lt_iff₀ hT]
    have hcle : c p.2 ≤ ∑ j, c j := single_le_sum (fun j _ => (hc j).le) (mem_univ _)
    calc r p.1 * c p.2 < K * c p.2 := mul_lt_mul_of_pos_right (hK _) (hc _)
      _ ≤ K * ∑ j, c j := mul_le_mul_of_nonneg_left hcle ((hr p.1).trans (hK _)).le
  · funext i
    simp only [row]
    rw [← sum_div, ← mul_sum, mul_div_assoc, div_self hT.ne', mul_one]
  · funext j
    simp only [col]
    rw [← sum_div, ← sum_mul, ← hsum, mul_div_right_comm, div_self (hsum ▸ hT).ne', one_mul]

/-- For n ≥ 1, real row sums r and column sums c with the same total T are the row sums of the
n × n table (r_i + c_j)/n − T/n². -/
theorem row_additive {n : ℕ} (hn : n ≠ 0) (r c : Fin n → ℝ) (hsum : ∑ i, r i = ∑ j, c j) :
    row (fun p : Fin n × Fin n => (r p.1 + c p.2) / n - (∑ i, r i) / n ^ 2) = r := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  funext i
  simp only [row, sum_sub_distrib, ← sum_div, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← hsum]
  field_simp
  ring

/-- For n ≥ 1 and any real vectors r and c indexed by Fin n, the n × n table
(r_i + c_j)/n − (∑_i r_i)/n² has column sums c. -/
theorem col_additive {n : ℕ} (hn : n ≠ 0) (r c : Fin n → ℝ) :
    col (fun p : Fin n × Fin n => (r p.1 + c p.2) / n - (∑ i, r i) / n ^ 2) = c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  funext j
  simp only [col, sum_sub_distrib, ← sum_div, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end Table

/-- If the margins of a forward vector x are the row and column sums of an n × n table with
every entry strictly between 0 and K, and n ≥ 1, then x satisfies every cut inequality with
capacity K other than those for (∅, ∅) and (all sinks, all sources) strictly. -/
theorem cutValue_lt_of_table {x : Forward n R s → ℝ} (hn : n ≠ 0) {y : Fin n × Fin n → ℝ}
    {K : ℝ} (hy : ∀ p, 0 < y p ∧ y p < K) (hr : Table.row y = sinkMargin x)
    (hc : Table.col y = sourceMargin x) (A B : Finset (Fin n))
    (h₀ : ¬(A = ∅ ∧ B = ∅)) (h₁ : ¬(A = univ ∧ B = univ)) :
    cutValue x A B < K * A.card * (n - B.card) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have h := Table.cut_lt_of_forall hy A B h₀ h₁
  rw [hr, hc, Fintype.card_fin] at h
  exact h

end MacdonaldFlow
