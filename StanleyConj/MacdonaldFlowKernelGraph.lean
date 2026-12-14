import StanleyConj.MacdonaldFlowKernelPositions

/-!
# Induction through the actual blocks

The graph starts with all original source edges. After each block
the initial sum is the difference word evaluated on the remaining
target series. Within a block we must keep track of the letters that
have already been chosen. The marked transfer accounts for these
choices with the block weight of `fd31fdf:notes/bdd_kernel_flows.md`,
§1, (1).
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical YoungDiagram

variable {n R s m : ℕ} {κ : YoungDiagram} {x : Fin n → QQt} {i j : ℕ}

/-- Induction statement after the first i whole blocks of κ. For every
demand of total at most m that vanishes on the positions already
processed, the weighted edge sum on this prefix equals the shift
word for those i rows of κ applied to the remaining coefficient. -/
def Complete (x : Fin n → QQt) (κ : YoungDiagram) (R s m i : ℕ) : Prop :=
  ∀ d : Target n R → ℕ, (∑ j, d j) ≤ m → PastZero (start κ i) d →
    prefixSum origin target (edgeSeries (s := s) κ x) (initial (start κ i)) m
      (completed κ i) d =
      pathSum x (fun a => extract (ready x s a) d) (word κ i) 0

/-- Induction statement after i whole blocks and j positions of the next
one. Remember the available letters and allow an arbitrary function w
of the active count. This generality lets the next position be idle
or replace w(h) by w(h+1) before `blockWeight` is applied. -/
def Within (x : Fin n → QQt) (κ : YoungDiagram) (R s m i j : ℕ) : Prop :=
  ∀ (w : ℕ → QQt) (d : Target n R → ℕ), (∑ l, d l) ≤ m → PastZero (start κ i+j) d →
    prefixSum origin target (edgeSeries (s := s) κ x) (initial (start κ i+j)) m
      (partialWeight κ i w) d =
      partialMap x (word κ i) w j (fun r => extract (series x s (start κ (i+1)) r) d)

/-- Each demand is bounded by the sum of all demands. -/
theorem demand_bound {V : Type*} [Fintype V] {d : V → ℕ} (hm : (∑ j, d j) ≤ m) (j : V) :
    d j ≤ m :=
  (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hm

/-- With zero completed blocks the original sources give the ready
series at the zero shift. -/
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

/-- Opening a new block introduces a weight at active count zero. -/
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

/-- Add one row of the graph and evaluate that vertex by partial
fractions. The weights of all earlier blocks stay unchanged. -/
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

/-- Once the positions of a block are processed, its actual weight
turns the marked transform into the next elementary operator. -/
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

/-- For regular sources and |κ| ≤ R, eliminate all positions used by
the word κ. Assume the remaining demands have total at most m and
are zero on the processed positions. The resulting prefix sum is
the shift recursion on `κ.rowLens` applied to the coefficients of
the remaining target series. The return-table cuts are imposed
later by `restrict_cuts`, after cancellation is available. -/
theorem prefixSum_word (hx : Regular x) (hr : κ.size ≤ R)
    {d : Target n R → ℕ} (hm : (∑ j, d j) ≤ m) (hd : PastZero κ.size d) :
    prefixSum origin target (edgeSeries (s := s) κ x) (initial κ.size) m
      (completed κ κ.length) d =
      pathSum x (fun a => extract (ready x s a) d) κ.rowLens 0 := by
  have hh (i : ℕ) (hi : i ≤ κ.length) : Complete x κ R s m i := by
    induction i with
    | zero => exact complete_zero _ _ _ _ _
    | succ i ih => exact (ih (by omega)).succ hx hi hr
  simpa only [start_length,word_length] using
    hh _ le_rfl d hm (by rwa [start_length])
end MacdonaldFlow.Kernel
