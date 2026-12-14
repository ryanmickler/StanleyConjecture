import StanleyConj.MacdonaldFlowKernelPositions

/-!
# Elimination of all positions of a word

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. This module completes step 2. It eliminates the
positions of the forward graph used by a word κ, block by block, and
shows that the constrained edge sum with the block weights equals the
shift sum of κ applied to the coefficients of the remaining target
series (`MacdonaldFlow.Kernel.prefixSum_word`). At this stage the
return-table cuts have not been imposed.

## Notation

Work in ℚ(q,t) with u := t⁻¹. Let x be an alphabet of n source letters
and κ a word with row lengths κ₀ ≥ ⋯ ≥ κ_{ℓ−1}. From
`MacdonaldFlowKernelPositions` take the list κ_{<i} of the first i row
lengths (`word`), the first position |κ_{<i}| of block i (`start`) and
the weights L_{κ_{<i}} (`completed`) and Λ_{κ,i,w} (`partialWeight`).
The constrained edge sum Σ(A, w, d) (`prefixSum`) is taken with the
origin and target maps and the edge series of
`MacdonaldFlowKernelEdges`, the edge set A = ℰ_{<k} of edges leaving a
source or one of the first k positions (`initial`) and the bound m on
edge values. The shift sum 𝒟_w F(a) for the alphabet x, the states
(a, S) and the linear maps Φ_{w,b,k} are those of
`MacdonaldFlowKernelWord`, and 𝒟_κ := 𝒟_w for the list w of the row
lengths of κ. From `MacdonaldFlowKernelState` take the coefficient
[T^d] P of a family of target series (`extract`), the family 𝔓_a of
target series at the shift vector a (`ready`) and the family 𝔗^τ_r of
target series in the state r (`series`) with the bound τ (`limit`). The
induction uses two statements:

* `Complete x κ R s m i`: after the first i blocks, for every demand
  vector d of total at most m that vanishes at the eliminated positions,
  Σ(ℰ_{<|κ_{<i}|}, L_{κ_{<i}}, d) = 𝒟_{κ_{<i}} F_d(0), where
  F_d(a) := [T^d] 𝔓_a.
* `Within x κ R s m i j`: after the first i blocks and j positions of
  block i, the same holds with the weight Λ_{κ,i,w}, for every weight
  function w, and with Φ_{κ_{<i},w,j} applied to r ↦ [T^d] 𝔗^τ_r on the
  right, where τ := |κ_{<i+1}|.

## Main results

* `MacdonaldFlow.Kernel.Within.succ`: for a regular alphabet, adding the
  next position of the current block preserves the statement. The
  position is eliminated by `prefixSum_transfer` and `emit_series`.
* `MacdonaldFlow.Kernel.Complete.succ`: completing block i with its
  block weight appends the elementary shift of degree κ_i, by
  `partialMap_complete`.
* `MacdonaldFlow.Kernel.prefixSum_word`: for a regular alphabet and
  |κ| ≤ R, the constrained edge sum over all positions of κ with all its
  block weights equals the shift sum of κ applied to the coefficients of
  the ready series.

## Sources

This is the iteration of the constant terms over the blocks in §2 of
the note `bdd_kernel_flows.md`, on the unpushed branch
`codex/bdd-circular-lattice` (commit `fd31fdf`), with the block weight
(1) of §1. The Lean outline is step 2 of
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical YoungDiagram

variable {n R s m : ℕ} {κ : YoungDiagram} {x : Fin n → QQt} {i j : ℕ}

/-- The induction statement after the first i blocks of κ. For every demand
vector d on the targets with total at most m that vanishes at the first
|κ_{<i}| positions, the constrained edge sum over the set ℰ_{<|κ_{<i}|} of
edges processed after these positions, weighted by L_{κ_{<i}}, equals
𝒟_{κ_{<i}} F_d(0) with F_d(a) := [T^d] 𝔓_a. -/
def Complete (x : Fin n → QQt) (κ : YoungDiagram) (R s m i : ℕ) : Prop :=
  ∀ d : Target n R → ℕ, (∑ j, d j) ≤ m → PastZero (start κ i) d →
    prefixSum origin target (edgeSeries (s := s) κ x) (initial (start κ i)) m
      (completed κ i) d =
      shiftSum x (fun a => extract (ready x s a) d) (word κ i) 0

/-- The induction statement after the first i blocks and j positions of
block i. For every weight function w of the active count of block i and
every demand vector d with total at most m that vanishes at the first
|κ_{<i}| + j positions, the constrained edge sum with the weight
Λ_{κ,i,w} equals Φ_{κ_{<i},w,j} applied to r ↦ [T^d] 𝔗^τ_r with
τ := |κ_{<i+1}|, the end of block i. The arbitrary weight w allows the
next position to be idle, or active with w(h) replaced by w(h+1),
before the block weight is fixed. -/
def Within (x : Fin n → QQt) (κ : YoungDiagram) (R s m i j : ℕ) : Prop :=
  ∀ (w : ℕ → QQt) (d : Target n R → ℕ), (∑ l, d l) ≤ m → PastZero (start κ i+j) d →
    prefixSum origin target (edgeSeries (s := s) κ x) (initial (start κ i+j)) m
      (partialWeight κ i w) d =
      partialMap x (word κ i) w j (fun r => extract (series x s (start κ (i+1)) r) d)

/-- If the demands have total at most m, each demand is at most m. -/
theorem demand_bound {V : Type*} [Fintype V] {d : V → ℕ} (hm : (∑ j, d j) ≤ m) (j : V) :
    d j ≤ m :=
  (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hm

/-- The statement holds after zero blocks: the edges leaving the sources
give the family 𝔓_0 of target series at the zero shift vector (`prefixSum_sources`,
`ready_zero`). -/
theorem complete_zero (x : Fin n → QQt) (κ : YoungDiagram) (R s m : ℕ) :
    Complete x κ R s m 0 := by
  intro d hm _
  have he : ∀ e ∈ (initial 0 : Finset (Forward n R s)), origin e = none := by
    intro e he
    have hh := (mem_filter.mp he).2
    rcases e with e|⟨k,i⟩|⟨p,b⟩|e
    · rfl
    · exact (Nat.not_lt_zero _ (hh k rfl)).elim
    · exact (Nat.not_lt_zero _ (hh p.val.1 rfl)).elim
    · rfl
  have hw : (completed κ 0 : (Forward n R s → ℕ) → QQt) = fun _ => 1 := by
    ext; simp [completed]
  rw [hw, show start κ 0 = 0 by simp [start], prefixSum_sources _ _ he (demand_bound hm),
    ready_zero]
  rfl

/-- Opening block i: the statement after i blocks implies the statement
after i blocks and zero positions of block i. With no position of
block i processed, Λ_{κ,i,w} = w(0) L_{κ_{<i}}, and Φ_{κ_{<i},w,0}
is w(0) times the shift sum (`partialMap_zero`). -/
theorem Complete.within_zero (h : Complete x κ R s m i) : Within x κ R s m i 0 := by
  intro w d hm hd
  rw [Nat.add_zero, partialMap_zero]
  simp only [series_univ]
  rw [← h d hm (by simpa using hd)]
  unfold prefixSum
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [partialWeight, used_start hb, card_empty]
  split <;> ring

/-- Adding the next position of block i. Assume a regular alphabet,
i < ℓ(κ), |κ_{<i}| + j < R and j < κ_i. If the statement holds after
j positions of block i, it holds after j + 1 positions. The proof adds
the outgoing edges of the position |κ_{<i}| + j and eliminates it by
`prefixSum_transfer`, with `emit_series` for the selected letters. The
weights of the earlier blocks are unchanged. -/
theorem Within.succ (hx : Regular x) (hi : i < κ.length) (hr : start κ i + j < R)
    (hj : j < κ.rowLen i) (h : Within x κ R s m i j) : Within x κ R s m i (j+1) := by
  intro w d hm hd
  let l : Fin R := ⟨start κ i + j,hr⟩
  have hl : l.val ∈ block κ i :=
    mem_block.mpr ⟨Nat.le_add_right _ _, by rw [start_succ]; exact Nat.add_lt_add_left hj _⟩
  let P := fun r : RecordState n => series (R := R) x s (start κ (i+1)) r
  let W := fun k : ℕ => partialWeight (n := n) (R := R) (s := s) κ i
    (fun a => w (a + if k = 0 then 0 else 1))
  let L := fun b : ℕ → QQt => partialMap x (word κ i) b j
  let y := fun r : RecordState n => nodes x r.1
  have hw : ∀ a ∈ box (initial l.val) m, ∀ b ∈ box (row l) m,
      partialWeight κ i w (a+b) = W (∑ e, b e) a := by
    intro a ha b hb
    unfold W partialWeight
    rw [completed_add hl hb, used_add hl ha hb]
  have hp : ∀ b ∈ box (row l : Finset (Forward n R s)) m, incoming target b ≤ d →
      prefixSum origin target (edgeSeries κ x) (initial l.val) m (W (∑ e, b e))
        (earlier target (.inl l) d b) =
        (if (∑ e, b e) = 0 then L w else L (fun h => w (h+1)))
          (fun r => extract (P r) (earlier target (.inl l) d b)) := by
    intro b _ hb
    have hm' := (sum_earlier (.inl l) hb).le.trans hm
    have hd' : PastZero (l.val+1) d := by simpa [l, Nat.add_assoc] using hd
    unfold W
    rw [show l.val = start κ i+j from rfl, h _ _ hm' (hd'.earlier b)]
    by_cases hb' : (∑ e, b e) = 0 <;> simp only [hb', ite_true, ite_false, add_zero] <;> rfl
  have hP (r : RecordState n) : P r (.inl l) = source z (y r) r.2 := by
    unfold P
    rw [series,ite_eq_left (mem_block.mp hl).2]
  have hd' : PastZero (l.val+1) d := by simpa [l, Nat.add_assoc] using hd
  rw [← Nat.add_assoc, show start κ i+j+1 = l.val+1 from rfl, initial_succ l,
    prefixSum_transfer (initial_disjoint l) (fun e he => (mem_filter.mp he).2)
      (row_later l) _ W hw P (L w) (L (fun a => w (a+1))) hp y
      (fun r => hx.inj r.1) (fun r => hx.ne r.1) Prod.snd hP
      (fun e _ => edgeSeries_zero _ _ e) (hd' l (Nat.lt_succ_self _)) (demand_bound hm),
    partialMap_succ]
  congr 1
  apply congrArg (L (fun a => w (a+1)))
  funext r
  unfold positive
  congr 1
  refine sum_congr rfl fun a ha => ?_
  rw [show P r = series x s (start κ (i+1)) r from rfl]
  exact congrArg (_ * ·) (emit_series κ x s (start κ (i+1)) l
    (fun b hb => sameBlock_iff hi hl hb) hd' r.1 ha)

/-- Completing block i. For a regular alphabet, i < ℓ(κ) and |κ| ≤ R, the
statement after i blocks implies the statement after i + 1 blocks. The
positions of block i are added by `Within.succ`, and the block weight
L_{n,κ_i,·} turns the block transform into the elementary shift of
degree κ_i by `partialMap_complete`. -/
theorem Complete.succ (hx : Regular x) (hi : i < κ.length) (hr : κ.size ≤ R)
    (h : Complete x κ R s m i) : Complete x κ R s m (i+1) := by
  have hh (k : ℕ) (hk : k ≤ κ.rowLen i) : Within x κ R s m i k := by
    induction k with
    | zero => exact h.within_zero
    | succ k ih =>
      have he : start κ i + κ.rowLen i ≤ R := by
        rw [← start_succ]
        rw [← start_length κ] at hr
        exact (start_mono κ (show i+1 ≤ κ.length from hi)).trans hr
      exact (ih (by omega)).succ hx hi (by omega) hk
  intro d hm hd
  have hw : (completed κ (i+1) : (Forward n R s → ℕ) → QQt) =
      partialWeight κ i (blockWeight n (κ.rowLen i)) := by
    funext b
    rw [completed, prod_range_succ]
    rfl
  rw [hw, start_succ, hh _ le_rfl _ d hm (by rwa [← start_succ]), word_succ,
    ← partialMap_complete hx]
  apply congrArg (partialMap x (word κ i) (blockWeight n (κ.rowLen i)) (κ.rowLen i))
  funext r
  exact extract_ready x s r hd

/-- Elimination of all positions of κ. Let x be a regular alphabet and
|κ| ≤ R. Let d be a demand vector of total at most m that vanishes at
the first |κ| positions. Then the constrained edge sum over the edges
processed after these positions, with all block weights of κ, equals
𝒟_κ F_d(0) with F_d(a) := [T^d] 𝔓_a. The return-table cuts
are imposed later by `restrict_cuts`. -/
theorem prefixSum_word (hx : Regular x) (hr : κ.size ≤ R)
    {d : Target n R → ℕ} (hm : (∑ j, d j) ≤ m) (hd : PastZero κ.size d) :
    prefixSum origin target (edgeSeries (s := s) κ x) (initial κ.size) m
      (completed κ κ.length) d =
      shiftSum x (fun a => extract (ready x s a) d) κ.rowLens 0 := by
  have hh (i : ℕ) (hi : i ≤ κ.length) : Complete x κ R s m i := by
    induction i with
    | zero => exact complete_zero _ _ _ _ _
    | succ i ih => exact (ih (by omega)).succ hx hi hr
  simpa only [start_length,word_length] using
    hh _ le_rfl d hm (by rwa [start_length])
end MacdonaldFlow.Kernel
