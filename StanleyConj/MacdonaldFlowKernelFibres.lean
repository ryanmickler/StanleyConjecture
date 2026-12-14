import StanleyConj.MacdonaldFlowKernelSlice

/-!
# Disintegration of the lattice sum by sink demands

We use the finite bounds n²s for a forward edge and ns for a sink.
Projection forgets the entire return table. Thus the only index
change needed in a fixed fibre is between a nonnegative integer
vector and its natural degrees.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Classical EnumerativeCombinatorics

variable {n R s : ℕ} {κ : YoungDiagram}

/-- All possible sink demands lie in this box. -/
def demands (n s : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ => range (n*s+1)

/-- The bound on the total sink demand also suffices for each edge. -/
theorem total_le {r : Fin n → ℕ} (hr : r ∈ demands n s) : (∑ i, r i) ≤ n^2*s := by
  calc
    _ ≤ ∑ _i : Fin n, n*s := sum_le_sum fun i _ =>
      Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hr i))
    _ = _ := by simp [sq, mul_assoc]

/-- The index change to natural assignments. -/
def degrees (f : Flow n R s) : Forward n R s → ℕ := fun e => (f e).toNat

/-- On projected lattice points the index change loses no information. -/
theorem asFlow_degrees {f : Flow n R s} (hf : f ∈ flows n R s) :
    asFlow (degrees f) = f := by
  funext e
  have hh := ((mem_flows_iff_cuts f).mp hf).1.1 e
  exact Int.toNat_of_nonneg (by simpa [intVec] using hh)

/-- The singleton sink cut bounds each sink total by ns. -/
theorem receipt_mem {f : Flow n R s} (hf : f ∈ flows n R s) :
    receipt (degrees f) ∈ demands n s := by
  have hh := ((mem_flows_iff_cuts f).mp hf).2
  rw [← asFlow_degrees hf,sink_asFlow] at hh
  apply Fintype.mem_piFinset.mpr
  intro i
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  have he := hh {i} ∅
  simp [mul_comm] at he
  exact_mod_cast he

/-- The total return capacity bounds each forward coordinate. -/
theorem edge_le {a : Forward n R s → ℕ} (ha : asFlow a ∈ flows n R s)
    (e : Forward n R s) : a e ≤ n^2*s := by
  obtain ⟨t,ht⟩ := (mem_latticePoints_iff _).mp ((mem_flows _).mp ha)
  have hh := forward_le ht e
  simp [intVec,asFlow] at hh
  exact_mod_cast hh

/-- In the box of total capacity, the restrictions are equivalent to
lattice membership, the stated sink degrees and zero throughput after
the last position of the word. -/
theorem mem_restricted {a : Forward n R s → ℕ} {r : Fin n → ℕ} :
    a ∈ restricted κ R s (n^2*s) r ↔
      (asFlow a ∈ flows n R s ∧ ∀ j : Fin R, κ.size ≤ j.val → throughput (asFlow a) j = 0) ∧
      receipt a = r := by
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

/-- Regroup the projected lattice sum of κ by the sink demand vector r.
Each demand is at most ns and the total at most n²s. Convert the
nonnegative integer edge values to natural degrees in that finite box.
The weight vanishes on flows with activity after position |κ|, and
the other flows occur exactly once in the corresponding `restricted`
sum. This rearrangement needs no regularity of X or Z. -/
theorem lattice_by_sink (x Z : Fin n → QQt) (κ : YoungDiagram) (R s : ℕ) :
    (latticeSum fun f : Flow n R s => wordWeight κ f * kernel x Z (margins f)) =
      ∑ r ∈ demands n s, (∏ i, Z i ^ r i) *
        ∑ a ∈ restricted κ R s (n^2*s) r, wordWeight κ (asFlow a) * ∏ j, x j ^ supply a j := by
  let S := (flows n R s).filter fun f =>
    ∀ j : Fin R, κ.size ≤ j.val → throughput f j = 0
  have he : (latticeSum fun f : Flow n R s => wordWeight κ f * kernel x Z (margins f)) =
      ∑ f ∈ S, wordWeight κ f * kernel x Z (margins f) := by
    symm
    refine sum_subset (filter_subset _ _) fun f hf hn => ?_
    have hh : ¬ ∀ j : Fin R, κ.size ≤ j.val → throughput f j = 0 :=
      fun h => hn (mem_filter.mpr ⟨hf,h⟩)
    rw [wordWeight,ite_eq_right hh,zero_mul]
  have hm : ∀ f ∈ S, receipt (degrees f) ∈ demands n s :=
    fun _ h => receipt_mem (mem_filter.mp h).1
  rw [he,← sum_fiberwise_of_maps_to (g := fun f => receipt (degrees f)) hm]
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
    rw [kernel_asFlow,(mem_restricted.mp ha).2,mul_left_comm]
end MacdonaldFlow.Kernel
