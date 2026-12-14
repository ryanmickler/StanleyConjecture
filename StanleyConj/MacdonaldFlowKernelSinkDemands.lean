import StanleyConj.MacdonaldFlowKernelSlice

/-!
# The lattice-point sum grouped by sink demands

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 4 identifies the lattice-point sum of the
flow polytope with the coefficient sums of steps 2 and 3. This module
groups the lattice-point sum of the weight of one word by the vector of
sink demands. On each group it replaces the integer forward vectors by
natural assignments in a finite box.

## Notation

Let ℰ be the set of forward edges. The lattice points of the flow
polytope 𝒫_{n,R,s}, the projection that forgets the return table
(`notes/inprogress/macdonald_flow_polytope/three_computations.md`, §2),
form the finite set 𝒫_{n,R,s} ∩ ℤ^ℰ (`MacdonaldFlow.flows`). The
lattice-point sum (`MacdonaldFlow.latticeSum`) sums a function over
them. Every forward coordinate of a lattice point is at most n²s, and
every sink margin is at most ns. The finite set of possible sink demand
vectors is {0, …, ns}^n, the set of r with rᵢ ≤ ns for all i
(`demands`). For an integer forward vector f, max(f, 0) is the natural
assignment with values max(f_e, 0) (`degrees`). For a natural
assignment a, ā is its integer forward vector, and rᵢ(a) and cⱼ(a) are
its sink and source degrees (`MacdonaldFlowKernelMargins`). The word
weight ω_κ(f) (`MacdonaldFlow.wordWeight`) and the sets 𝔄^cut_m(r)
(`restricted`) are those of `MacdonaldFlowKernelSlice`, the latter
taken here with m = n²s. For an integer forward vector f
with margins r(f) and c(f), Z^{r(f)} x^{c(f)} is the monomial of its
margins at source letters x and sink letters Z.

## Main results

* `MacdonaldFlow.Kernel.mem_restricted`: a natural assignment a lies in
  𝔄^cut_{n²s}(r) if and only if ā is a lattice point, it has zero
  throughput at the positions at least |κ|, and the sink degrees of a
  are r.
* `MacdonaldFlow.Kernel.lattice_by_sink`: for all source letters x and
  sink letters Z,

      ∑_{f ∈ 𝒫_{n,R,s} ∩ ℤ^ℰ} ω_κ(f) Z^{r(f)} x^{c(f)}
        = ∑_{r ∈ {0, …, ns}^n} ∏ᵢ Zᵢ^(rᵢ) ∑_{a ∈ 𝔄^cut_{n²s}(r)} ω_κ(ā) ∏ⱼ xⱼ^(cⱼ(a)).

  No regularity of x or Z is assumed.

## Sources

The flow polytope and its lattice points are in
`notes/inprogress/macdonald_flow_polytope/three_computations.md`, §2.
The Lean outline is step 4 of
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Classical EnumerativeCombinatorics

variable {n R s : ℕ} {κ : YoungDiagram}

/-- The finite set {0, …, ns}^n of possible sink demand vectors: the functions
r : {0, …, n−1} → ℕ with rᵢ ≤ ns for every i. -/
def demands (n s : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ => range (n*s+1)

/-- For r ∈ {0, …, ns}^n, the total demand ∑ᵢ rᵢ is at most n · ns = n²s.
This is also the bound on each forward coordinate. -/
theorem total_le {r : Fin n → ℕ} (hr : r ∈ demands n s) : (∑ i, r i) ≤ n^2*s := by
  calc
    _ ≤ ∑ _i : Fin n, n*s := sum_le_sum fun i _ =>
      Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hr i))
    _ = _ := by simp [sq, mul_assoc]

/-- The natural assignment max(f, 0) with values max(f_e, 0) on the
forward edges e. On nonnegative vectors it is inverse to a ↦ ā. -/
def degrees (f : Flow n R s) : Forward n R s → ℕ := fun e => (f e).toNat

/-- For a lattice point f of 𝒫_{n,R,s}, the integer forward vector of
max(f, 0) is f, since the coordinates of f are nonnegative. -/
theorem asFlow_degrees {f : Flow n R s} (hf : f ∈ flows n R s) :
    asFlow (degrees f) = f := by
  funext e
  have hh := ((mem_flows_iff_cuts f).mp hf).1.1 e
  exact Int.toNat_of_nonneg (by simpa [intVec] using hh)

/-- For a lattice point f, the sink degrees of max(f, 0) lie in
{0, …, ns}^n. The cut inequality for a single sink and the empty set of
sources bounds each sink margin by s · n. -/
theorem sinkDegree_mem {f : Flow n R s} (hf : f ∈ flows n R s) :
    sinkDegree (degrees f) ∈ demands n s := by
  have hh := ((mem_flows_iff_cuts f).mp hf).2
  rw [← asFlow_degrees hf,sink_asFlow] at hh
  apply Fintype.mem_piFinset.mpr
  intro i
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  have he := hh {i} ∅
  simp [mul_comm] at he
  exact_mod_cast he

/-- If ā is a lattice point, then a(e) ≤ n²s for every forward edge
e, since each forward coordinate is at most the total return capacity
(`MacdonaldFlow.forward_le`). -/
theorem edge_le {a : Forward n R s → ℕ} (ha : asFlow a ∈ flows n R s)
    (e : Forward n R s) : a e ≤ n^2*s := by
  obtain ⟨t,ht⟩ := (mem_latticePoints_iff _).mp ((mem_flows _).mp ha)
  have hh := forward_le ht e
  simp [intVec,asFlow] at hh
  exact_mod_cast hh

/-- With the box bound n²s, a natural assignment a lies in
𝔄^cut_{n²s}(r) if and only if ā is a lattice point of
𝒫_{n,R,s}, ā has zero throughput at every position j ≥ |κ|, and the
sink degrees of a are r. -/
theorem mem_restricted {a : Forward n R s → ℕ} {r : Fin n → ℕ} :
    a ∈ restricted κ R s (n^2*s) r ↔
      (asFlow a ∈ flows n R s ∧ ∀ j : Fin R, κ.size ≤ j.val → throughput (asFlow a) j = 0) ∧
      sinkDegree a = r := by
  simp only [restricted,slice,mem_filter,mem_box,balance_demand_iff,← spare_iff]
  have hb : Binary a ↔ ∀ j i p, intVec (asFlow a) (direct j i p) ≤ 1 := by
    simp [Binary,intVec,asFlow]
  constructor
  · rintro ⟨⟨⟨_,hz⟩,⟨hc,rfl⟩,hd⟩,ht⟩
    refine ⟨⟨(mem_flows_iff_cuts _).mpr ⟨⟨?_,hb.mp hd,hc⟩,?_⟩,hz⟩,rfl⟩
    · simp [intVec,asFlow]
    · rwa [sink_asFlow,source_asFlow]
  · rintro ⟨⟨hf,hz⟩,rfl⟩
    obtain ⟨⟨_,hd,hc⟩,ht⟩ := (mem_flows_iff_cuts _).mp hf
    rw [sink_asFlow,source_asFlow] at ht
    exact ⟨⟨⟨edge_le hf,hz⟩,⟨hc,rfl⟩,hb.mpr hd⟩,ht⟩

/-- The lattice-point sum grouped by sink demands. For all x, Z, κ, R
and s,

    ∑_{f ∈ 𝒫_{n,R,s} ∩ ℤ^ℰ} ω_κ(f) · Z^{r(f)} x^{c(f)}
      = ∑_{r ∈ {0, …, ns}^n} ∏ᵢ Zᵢ^(rᵢ) ∑_{a ∈ 𝔄^cut_{n²s}(r)} ω_κ(ā) ∏ⱼ xⱼ^(cⱼ(a)).

The word weight vanishes on flows with positive throughput at a
position j ≥ |κ|. Every other lattice point occurs exactly once on the
right, as ā for a = max(f, 0). The return table of a lattice
point is not a summation index. No regularity of x or Z is used. -/
theorem lattice_by_sink (x Z : Fin n → QQt) (κ : YoungDiagram) (R s : ℕ) :
    (latticeSum fun f : Flow n R s => wordWeight κ f * marginMonomial x Z (margins f)) =
      ∑ r ∈ demands n s, (∏ i, Z i ^ r i) *
        ∑ a ∈ restricted κ R s (n^2*s) r, wordWeight κ (asFlow a) * ∏ j, x j ^ sourceDegree a j := by
  let S := (flows n R s).filter fun f =>
    ∀ j : Fin R, κ.size ≤ j.val → throughput f j = 0
  have he : (latticeSum fun f : Flow n R s => wordWeight κ f * marginMonomial x Z (margins f)) =
      ∑ f ∈ S, wordWeight κ f * marginMonomial x Z (margins f) := by
    symm
    refine sum_subset (filter_subset _ _) fun f hf hn => ?_
    have hh : ¬ ∀ j : Fin R, κ.size ≤ j.val → throughput f j = 0 :=
      fun h => hn (mem_filter.mpr ⟨hf,h⟩)
    rw [wordWeight,ite_eq_right hh,zero_mul]
  have hm : ∀ f ∈ S, sinkDegree (degrees f) ∈ demands n s :=
    fun _ h => sinkDegree_mem (mem_filter.mp h).1
  rw [he,← sum_fiberwise_of_maps_to (g := fun f => sinkDegree (degrees f)) hm]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  symm
  refine sum_bij' (fun a _ => asFlow a) (fun f _ => degrees f) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have he : degrees (asFlow a) = a := by funext e; simp [degrees,asFlow]
    simpa only [S, mem_filter, he, mem_restricted] using ha
  · intro f hf
    obtain ⟨hf,hr⟩ := mem_filter.mp hf
    rw [mem_restricted,asFlow_degrees (mem_filter.mp hf).1]
    exact ⟨mem_filter.mp hf,hr⟩
  · intro a _
    funext e
    simp [degrees,asFlow]
  · exact fun f hf => asFlow_degrees (mem_filter.mp (mem_filter.mp hf).1).1
  · intro a ha
    rw [marginMonomial_asFlow,(mem_restricted.mp ha).2,mul_left_comm]
end MacdonaldFlow.Kernel
