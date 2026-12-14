import StanleyConj.MacdonaldFlowKernelMargins
import StanleyConj.MacdonaldFlowKernelCuts

/-!
# The signed word sum at fixed sink demands

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 4 identifies the coefficient sums of
step 2 with sums of signed word weights over flows. This module fixes a
word κ and sink demands r. It shows that the edge series give the edge
factors of the word weight together with the source monomial, and that
the counts of active positions give its block factors. It then imposes
the return-table cuts of step 3 without changing the value.

## Notation

Work in ℚ(q,t). Let κ be a word with |κ| ≤ R, r : {0, …, n−1} → ℕ the
sink demands and m a bound on the edge values with ∑ᵢ rᵢ ≤ m. Let x be
an alphabet of n source letters. For a natural assignment a on the
forward edges, cⱼ(a) is its source degree (`sourceDegree`) and ā its
integer forward vector (`MacdonaldFlowKernelMargins`). The word weight
ω_κ(f) (`MacdonaldFlow.wordWeight`) of an integer forward vector f is
the product of the edge weights ε_κ(e, f(e)) (`MacdonaldFlow.edgeWeight`)
and of the block weights ∏ᵢ L_{n, κᵢ, hᵢ(f)}, where hᵢ(f) is the number
of active positions of block i, if f has zero throughput at every
position at least |κ|, and 0 otherwise. For fixed κ, R and s, let 𝔄_m(r) (`slice`) be the set of
assignments a supported on the edges leaving a source or one of the
first |κ| positions, with values at most m, that satisfy the balance
condition with the demand vector of r and have binary direct edges.
Let 𝔄^cut_m(r) ⊆ 𝔄_m(r) (`restricted`) consist of those a for which r
and c(a) satisfy the return-table cuts (`MacdonaldFlow.Table.Cuts`).
The terminal function Π_{s,r}(x; a) := ∏ᵢ [T^(rᵢ)] 𝔰_a (`sinkProduct`),
with the sink series 𝔰_a (`sink`), is that of
`MacdonaldFlowKernelSourceScaling`. The coefficient [T^d] P of a family
of target series (`extract`) and the family 𝔓_a of target series at
the shift vector a (`ready`) are those of `MacdonaldFlowKernelState`.
The shift sum 𝒟_w F(a) for the alphabet x is that of
`MacdonaldFlowKernelWord`, and 𝒟_κ := 𝒟_w for the list w of the row
lengths of κ.

## Main results

* `MacdonaldFlow.Kernel.slice_sum`: for a regular alphabet x,
  ∑_{a ∈ 𝔄_m(r)} ω_κ(ā) ∏ⱼ xⱼ^(cⱼ(a)) = 𝒟_κ Π_{s,r}(x; ·)(0).
* `MacdonaldFlow.Kernel.restricted_sum`: the same holds for the sum
  over 𝔄^cut_m(r) if moreover ℓ(κ) ≤ s.

## Sources

The edge table and the block weight (1) are in the note
`bdd_kernel_flows.md`, §1, and the constant terms are in §2 of the same
note, on the unpushed branch `codex/bdd-circular-lattice` (commit
`fd31fdf`). The Lean outline is step 4 of
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Classical

variable {n R s m : ℕ} {κ : YoungDiagram} {x : Fin n → QQt}

/-- The product of the source letters of the edges, each to the power of
its value under a, is the source monomial ∏ⱼ xⱼ^(cⱼ(a)). -/
theorem letters_prod (x : Fin n → QQt) (a : Forward n R s → ℕ) :
    (∏ e, letter x e ^ a e) = ∏ j, x j ^ sourceDegree a j := by
  have he (e : Forward n R s) : letter x e ^ a e =
      ∏ j, if (graph n R s).src (.inl e) = .inl j then x j ^ a e else 1 := by
    rcases e with e|e|e|e <;> simp [graph,letter]
  simp_rw [he]
  rw [prod_comm]
  exact prod_congr rfl fun j _ => by rw [← prod_filter, prod_pow_eq_pow_sum]; rfl

/-- Edge series and block weights give the word weight. Let a vanish
outside the edges leaving a source or one of the first |κ| positions.
Then the product of the coefficients of the edge series at a, times
the product of the block weights of all blocks of κ, equals
ω_κ(ā) ∏ⱼ xⱼ^(cⱼ(a)) if every direct edge has value at most 1, and 0
otherwise. -/
theorem weight_completed (κ : YoungDiagram) (x : Fin n → QQt) {a : Forward n R s → ℕ}
    (ha : ∀ e ∉ initial κ.size, a e = 0) :
    weight (edgeSeries κ x) (initial κ.size) a * completed κ κ.length a =
      if Binary a then wordWeight κ (asFlow a) * ∏ j, x j ^ sourceDegree a j else 0 := by
  unfold weight
  rw [prod_subset (subset_univ _) (fun e _ hn => by rw [ha e hn, edgeSeries_zero])]
  split
  next hb =>
    have he (e : Forward n R s) : ∀ j i p, e = direct j i p → a e ≤ 1 := by
      rintro j i p rfl
      exact hb j i p
    have hc (i : ℕ) : activeCount κ i (asFlow a) = (used κ i a).card := by
      simp [activeCount,used,throughput_asFlow]
    have hw (e : Forward n R s) : PowerSeries.coeff (a e) (edgeSeries κ x e) =
        edgeWeight κ e (asFlow a e) * (letter x e)^a e := by
      rw [edgeSeries_coeff,ite_eq_left (he e)]
      rfl
    rw [wordWeight,ite_eq_left ((spare_iff a κ.size).mpr ha)]
    simp only [hw,prod_mul_distrib,letters_prod,hc,completed]
    rw [mul_right_comm]
  next hb =>
    unfold Binary at hb
    push Not at hb
    obtain ⟨j,i,p,h⟩ := hb
    have hh : ¬ ∀ j' i' p', direct (R := R) j i p = direct j' i' p' → a (direct j i p) ≤ 1 :=
      fun hl => h.not_ge (hl j i p rfl)
    rw [prod_eq_zero (mem_univ (direct (R := R) j i p)) (by rw [edgeSeries_coeff,ite_eq_right hh]),zero_mul]

/-- The finite set 𝔄_m(r) of natural assignments a on the forward edges that are
supported on the edges leaving a source or one of the first |κ|
positions and have all values at most m, such that a satisfies the
balance condition with the demand vector of r and every direct edge has
value at most 1. By `balance_demand_iff` the balance condition says
that a is conserved at the intermediate positions and has sink degrees
r. The return-table cuts are imposed separately in 𝔄^cut_m(r). -/
def slice (κ : YoungDiagram) (R s m : ℕ) (r : Fin n → ℕ) :=
  (box (initial κ.size : Finset (Forward n R s)) m).filter fun a =>
    incoming target a = outgoing origin a + demand r ∧ Binary a

/-- The subset 𝔄^cut_m(r) of 𝔄_m(r) of the assignments a for which the
sink demands r and the source degrees c(a) satisfy the return-table
cuts. By conservation the two margins have equal totals, so these are
the assignments that admit a real return table. The return table is a
witness for membership and is not summed over. -/
def restricted (κ : YoungDiagram) (R s m : ℕ) (r : Fin n → ℕ) :=
  (slice κ R s m r).filter fun a =>
    Table.Cuts s (fun i => (r i : ℝ)) (fun j => (sourceDegree a j : ℝ))

/-- Let d be the demand vector of r, which vanishes at the intermediate
positions. Then [T^d] 𝔓_a = Π_{s,r}(x; a), where 𝔓_a is the family of
target series of `MacdonaldFlowKernelState` at the shift vector a.
Every source product at an intermediate position has constant term 1. -/
theorem extract_demand (x : Fin n → QQt) (s R : ℕ) (r a : Fin n → ℕ) :
    extract (ready x s a) (demand (R := R) r) = sinkProduct s r x a := by
  simp [extract,Fintype.prod_sum_type,demand,ready,source_zero,sinkProduct]

/-- The signed word sum before the cuts. For a regular alphabet x, |κ| ≤ R
and ∑ᵢ rᵢ ≤ m,

    ∑_{a ∈ 𝔄_m(r)} ω_κ(ā) ∏ⱼ xⱼ^(cⱼ(a)) = 𝒟_κ Π_{s,r}(x; ·)(0).

It follows from `prefixSum_word`, `weight_completed` and
`extract_demand`. -/
theorem slice_sum (hx : Regular x) (hr : κ.size ≤ R) (s : ℕ)
    {r : Fin n → ℕ} (hm : (∑ i, r i) ≤ m) :
    ∑ a ∈ slice κ R s m r, wordWeight κ (asFlow a) * ∏ j, x j ^ sourceDegree a j =
      shiftSum x (sinkProduct s r x) κ.rowLens 0 := by
  have hd : (∑ v, demand (R := R) r v) ≤ m := by
    simpa [Fintype.sum_sum_type,demand] using hm
  have hp := prefixSum_word (s := s) hx hr hd (fun _ _ => rfl)
  simp only [extract_demand] at hp
  rw [← hp,slice,sum_filter,prefixSum]
  refine sum_congr rfl fun a ha => ?_
  rw [weight_completed κ x (mem_box.mp ha).2]
  split_ifs <;> simp_all only [and_true, and_false, not_true_eq_false, false_and]

/-- The signed word sum with the return-table cuts. For a regular alphabet
x, |κ| ≤ R, ℓ(κ) ≤ s and ∑ᵢ rᵢ ≤ m,

    ∑_{a ∈ 𝔄^cut_m(r)} ω_κ(ā) ∏ⱼ xⱼ^(cⱼ(a)) = 𝒟_κ Π_{s,r}(x; ·)(0).

The bound m need only dominate
the total demand. `slice_sum` evaluates the sum before the cuts, and
`restrict_cuts` shows that the terms excluded by the cuts sum to zero. -/
theorem restricted_sum (hx : Regular x) (hr : κ.size ≤ R) (hs : κ.length ≤ s)
    {r : Fin n → ℕ} (hm : (∑ i, r i) ≤ m) :
    ∑ a ∈ restricted κ R s m r, wordWeight κ (asFlow a) * ∏ j, x j ^ sourceDegree a j =
      shiftSum x (sinkProduct s r x) κ.rowLens 0 := by
  exact restrict_cuts r (slice κ R s m r) sourceDegree (fun a => wordWeight κ (asFlow a))
    κ.rowLens (by simpa [YoungDiagram.length] using hs) (fun _ h => slice_sum h hr s hm) hx
end MacdonaldFlow.Kernel
