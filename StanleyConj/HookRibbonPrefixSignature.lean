import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A reversible rule for strict chains in northwest rectangles

Section 2 of the unpublished `prefix_count.md` at `6ea539c`, for the arrays in
`bdd_circular_heights.md` §3 at `52e4bc7`. Rows are padded by zeros and indexed
from zero. A multiplicity enters from the end of a row. The forward and reverse
recursions use only natural numbers. In a window [L,M], the new part is min
(L+c) κ and the old part is max v (M-c'), where c and c' are the two carries.
-/

namespace SymFun.HookRibbon.Circular.PrefixSignature

open Finset

/-- A row of natural parts, with zero padding imposed by `Fits`. -/
abbrev Row := ℕ → ℕ

/-- The row has at most n parts. -/
def Fits (n : ℕ) (r : Row) : Prop := ∀ i, n ≤ i → r i = 0

/-- A partition of length at most n, allowing arbitrary zero padding. -/
def Shape (n : ℕ) (r : Row) : Prop := Antitone r ∧ Fits n r

/-- The longer row interlaces the shorter row. -/
def Inter (r q : Row) : Prop := ∀ i, r (i+1) ≤ q i ∧ q i ≤ r i

/-- Weight through the first n parts. -/
def weight (n : ℕ) (r : Row) := ∑ i ∈ range n, r i

variable {n m i : ℕ} {μ ν κ τ : Row}

/-- Interlacing forces the longer row to decrease weakly. -/
theorem Inter.antitone (h : Inter μ κ) : Antitone μ :=
  antitone_nat_of_succ_le fun i => (h i).1.trans (h i).2

/-- Interlacing forces the shorter row to decrease weakly. -/
theorem Inter.antitone_right (h : Inter μ κ) : Antitone κ :=
  antitone_nat_of_succ_le fun i => (h (i+1)).2.trans (h i).1

/-- A bound on the number of parts also bounds every interlaced predecessor. -/
theorem Inter.fits_right (h : Inter μ κ) (hm : Fits n μ) : Fits n κ := by
  intro i hi
  exact Nat.eq_zero_of_le_zero ((h i).2.trans_eq (hm i hi))

/-- Adding an interlaced successor adds at most one part. -/
theorem Inter.fits (h : Inter μ κ) (hk : Fits n κ) : Fits (n+1) μ := by
  rintro (_|i) hi
  · omega
  exact Nat.eq_zero_of_le_zero ((h i).1.trans_eq (hk i (by omega)))

/-- A zero-padded row can be given a larger bound. -/
theorem Fits.mono (h : Fits n μ) (e : n ≤ m) : Fits m μ :=
  fun i hi => h i (e.trans hi)

/-- The minimum of the two current parts. -/
def small (μ ν : Row) (i : ℕ) := min (μ i) (ν i)

/-- The maximum of the two current parts. -/
def large (μ ν : Row) (i : ℕ) := max (μ i) (ν i)

/-- The common predecessor fits the window for each index. -/
theorem window (h : Inter μ κ) (g : Inter ν κ) (i : ℕ) :
    large μ ν (i+1) ≤ κ i ∧ κ i ≤ small μ ν i :=
  ⟨max_le (h i).1 (g i).1,le_min (h i).2 (g i).2⟩

/-- Part written one place farther down the new row. -/
def put (l x c : ℕ) := min (l+c) x

/-- Remaining carry towards the first part. -/
def pass (l u x c : ℕ) := c + u + l - (x + put l x c)

/-- The old part reconstructed from the new part and the outgoing carry. -/
def takeBack (u v d : ℕ) := max v (u-d)

/-- Carry reconstructed towards the end of the row. -/
def sendBack (l u v d : ℕ) := d + takeBack u v d + v - (u+l)

/-- One step preserves its bounds and the local sum. -/
theorem step_sum {l u x : ℕ} (hl : l ≤ x) (hu : x ≤ u) (c : ℕ) :
    l ≤ put l x c ∧ put l x c ≤ u ∧ pass l u x c + x + put l x c = c + u + l := by
  unfold pass put
  omega

/-- A reverse step recovers both inputs of a forward step. -/
theorem step_left {l u x : ℕ} (hl : l ≤ x) (hu : x ≤ u) (c : ℕ) :
    takeBack u (put l x c) (pass l u x c) = x ∧
      sendBack l u (put l x c) (pass l u x c) = c := by
  unfold sendBack takeBack pass put
  omega

/-- A forward step recovers both reverse inputs, and the recovered part
lies in the required common window. -/
theorem step_right {l u v : ℕ} (hl : l ≤ v) (hu : v ≤ u) (d : ℕ) :
    l ≤ takeBack u v d ∧ takeBack u v d ≤ u ∧
    put l (takeBack u v d) (sendBack l u v d) = v ∧
    pass l u (takeBack u v d) (sendBack l u v d) = d := by
  unfold sendBack takeBack pass put
  omega

/-- The incoming multiplicity at the end of the common predecessor is
passed through its parts from last to first. -/
def down (n : ℕ) (μ ν κ : Row) (m i : ℕ) : ℕ :=
  if i < n then pass (large μ ν (i+1)) (small μ ν i) (κ i) (down n μ ν κ m (i+1))
  else m
termination_by n-i

/-- The new row, including its leading part. -/
def forward (n : ℕ) (μ ν κ : Row) (m : ℕ) : Row
  | 0 => large μ ν 0 + down n μ ν κ m 0
  | i+1 => put (large μ ν (i+1)) (κ i) (down n μ ν κ m (i+1))

/-- Starting with the excess in the leading part, reconstruct the carries. -/
def up (μ ν τ : Row) : Row
  | 0 => τ 0 - large μ ν 0
  | i+1 => sendBack (large μ ν (i+1)) (small μ ν i) (τ (i+1)) (up μ ν τ i)

/-- The common predecessor determined by the two neighbors and output. -/
def prior (μ ν τ : Row) (i : ℕ) :=
  takeBack (small μ ν i) (τ (i+1)) (up μ ν τ i)

/-- Inverse cell operation. The last recovered carry is the multiplicity. -/
def backward (n : ℕ) (μ ν τ : Row) : Row × ℕ :=
  (prior μ ν τ, up μ ν τ n)

/-- Interlacing at the output is equivalent to the leading inequality
and the window inequalities for the remaining parts. -/
theorem output_iff : Inter τ μ ∧ Inter τ ν ↔
    large μ ν 0 ≤ τ 0 ∧
    ∀ i, large μ ν (i+1) ≤ τ (i+1) ∧ τ (i+1) ≤ small μ ν i := by
  unfold Inter large small
  constructor
  · rintro ⟨h,g⟩
    exact ⟨max_le (h 0).2 (g 0).2,fun i =>
      ⟨max_le (h (i+1)).2 (g (i+1)).2,le_min (h i).1 (g i).1⟩⟩
  · rintro ⟨z,s⟩
    have top : ∀ i, max (μ i) (ν i) ≤ τ i
      | 0 => z
      | i+1 => (s i).1
    constructor <;> intro i <;> specialize top i <;> specialize s i <;> omega

/-- Every forward output interlaces both neighbors. -/
theorem forward_inter (h : Inter μ κ) (g : Inter ν κ) (n m : ℕ) :
    Inter (forward n μ ν κ m) μ ∧ Inter (forward n μ ν κ m) ν := by
  apply output_iff.mpr
  refine ⟨by simp [forward],fun i => ?_⟩
  obtain ⟨l,u⟩ := window h g i
  exact ⟨(step_sum l u _).1,(step_sum l u _).2.1⟩

/-- Recovering from any common successor gives a common predecessor. -/
theorem prior_inter (h : Inter τ μ) (g : Inter τ ν) :
    Inter μ (prior μ ν τ) ∧ Inter ν (prior μ ν τ) := by
  have w (i : ℕ) := (output_iff.mp ⟨h,g⟩).2 i
  constructor <;> intro i <;>
    have b := step_right (w i).1 (w i).2 (up μ ν τ i) <;>
    unfold prior <;> simp only [large,small] at b ⊢ <;> omega

/-- The reverse recursion recovers every carry through position n. -/
theorem up_forward (h : Inter μ κ) (g : Inter ν κ) (hi : i ≤ n) :
    up μ ν (forward n μ ν κ m) i = down n μ ν κ m i := by
  induction i with
  | zero => simp [up,forward]
  | succ i ih =>
    have l : i < n := hi
    obtain ⟨lo,hi'⟩ := window h g i
    rw [up,ih l.le,forward,down.eq_1 n μ ν κ m i,ite_eq_left l]
    exact (step_left lo hi' _).2

/-- The whole common predecessor and the multiplicity are recovered.
One neighbor of length at most n suffices for the left inverse. -/
theorem backward_forward (h : Inter μ κ) (g : Inter ν κ) (hm : Fits n μ) (m : ℕ) :
    backward n μ ν (forward n μ ν κ m) = (κ,m) := by
  apply Prod.ext
  · funext i
    change prior _ _ _ i = κ i
    rw [prior,forward]
    by_cases l : i < n
    · obtain ⟨lo,hi⟩ := window h g i
      rw [up_forward h g l.le,down.eq_1 n μ ν κ m i,ite_eq_left l]
      exact (step_left lo hi _).1
    · have hi : n ≤ i := by omega
      simp [h.fits_right hm i hi,takeBack,small,hm i hi,put]
  · change up _ _ _ n = m
    rw [up_forward h g le_rfl,down,ite_eq_right (by omega)]

/-- In the reverse direction the final multiplicity suffices to start
the forward recursion, recovering all intermediate carries. -/
theorem down_prior (h : Inter τ μ) (g : Inter τ ν) (hi : i ≤ n) :
    down n μ ν (prior μ ν τ) (up μ ν τ n) i = up μ ν τ i := by
  induction hi using Nat.decreasingInduction with
  | self => rw [down,ite_eq_right (by omega)]
  | of_succ i hi ih =>
    obtain ⟨l,u⟩ := (output_iff.mp ⟨h,g⟩).2 i
    rw [down,ite_eq_left hi,ih,up.eq_2 μ ν τ i,prior]
    exact (step_right l u _).2.2.2

/-- Every successor of two rows with at most n parts is reconstructed
exactly by applying the forward operation to the inverse pair. -/
theorem forward_backward (h : Inter τ μ) (g : Inter τ ν) (hm : Fits n μ) :
    forward n μ ν (backward n μ ν τ).1 (backward n μ ν τ).2 = τ := by
  change forward n μ ν (prior μ ν τ) (up μ ν τ n) = τ
  funext i
  obtain ⟨l,u⟩ := output_iff.mp ⟨h,g⟩
  cases i with
  | zero => rw [forward,down_prior h g (Nat.zero_le _),up]; omega
  | succ i =>
    rw [forward]
    by_cases lt : i < n
    · rw [down_prior h g lt,up.eq_2 μ ν τ i,prior]
      exact (step_right (u i).1 (u i).2 _).2.2.1
    · have hi : n ≤ i := by omega
      rw [h.fits hm _ (by omega), (prior_inter h g).1.fits_right hm i hi]
      simp [put]

/-- A partial weight identity including the carry and the larger
neighbor at the boundary of the summation. -/
theorem weight_partial (h : Inter μ κ) (g : Inter ν κ) (m : ℕ) (hi : i ≤ n) :
    weight (i+1) (forward n μ ν κ m) + weight i κ =
      weight i μ + weight i ν + large μ ν i + down n μ ν κ m i := by
  induction i with
  | zero => simp [weight,forward]
  | succ i ih =>
    have lt : i < n := hi
    specialize ih lt.le
    obtain ⟨l,u⟩ := window h g i
    have step := (step_sum l u (down n μ ν κ m (i+1))).2.2
    rw [down.eq_1 n μ ν κ m i,ite_eq_left lt] at ih
    have e : small μ ν i + large μ ν i = μ i + ν i := by unfold small large; omega
    unfold weight at ih ⊢
    rw [sum_range_succ _ (i+1),sum_range_succ κ,sum_range_succ μ,sum_range_succ ν,forward]
    omega

/-- Weight identity for a single northwest rectangle. -/
theorem forward_weight (h : Inter μ κ) (g : Inter ν κ)
    (hm : Fits n μ) (hn : Fits n ν) (m : ℕ) :
    weight (n+1) (forward n μ ν κ m) + weight n κ = weight n μ + weight n ν + m := by
  have e := weight_partial h g m (le_refl n)
  rw [down.eq_1 n μ ν κ m n,ite_eq_right (by omega),large,hm n le_rfl,hn n le_rfl] at e
  simpa using e


/-- The carry is unchanged below the two neighboring partitions. -/
theorem down_empty (h : Inter μ κ) (hm : Fits i μ) (hn : Fits i ν) (n m : ℕ) :
    down n μ ν κ m i = m := by
  by_cases hi : i ≤ n
  · induction hi using Nat.decreasingInduction with
    | self => rw [down,ite_eq_right (by omega)]
    | of_succ k hk ih =>
      have h' := ih (hm.mono (Nat.le_succ _)) (hn.mono (Nat.le_succ _))
      rw [down,ite_eq_left hk,h']
      simp [pass,put,large,small,hm _ le_rfl,hm _ (Nat.le_succ _),
        hn _ (Nat.le_succ _),h.fits_right hm _ le_rfl]
  · rw [down,ite_eq_right (by omega)]

/-- A row has exactly k positive parts, in its first k positions. -/
def HasLength (r : Row) (k : ℕ) : Prop := ∀ i, 0 < r i ↔ i < k

/-- Exact length implies the corresponding padding bound. -/
theorem HasLength.fits (h : HasLength μ i) : Fits i μ := by
  intro j hj
  have := h j
  omega

/-- The local rule computes the strict-chain recurrence. A positive cell
can extend the northwest chain by one, independently of its multiplicity. -/
theorem forward_length {r s t : ℕ} (h : Inter μ κ) (g : Inter ν κ)
    (hr : HasLength μ r) (hs : HasLength ν s) (ht : HasLength κ t) (n m : ℕ) :
    HasLength (forward n μ ν κ m) (max (max r s) (t + if 0 < m then 1 else 0)) := by
  intro i
  have hμ := hr i
  have hν := hs i
  obtain ⟨a,b⟩ := forward_inter h g n m
  by_cases pos : i < max r s
  · have := (a i).2
    have := (b i).2
    omega
  have hm := hr.fits.mono (show r ≤ i by omega)
  have hn := hs.fits.mono (show s ≤ i by omega)
  have hk := h.fits_right hm i le_rfl
  have hi := ht i
  have z : large μ ν i = 0 := by unfold large; rw [hm i le_rfl,hn i le_rfl]; rfl
  cases i with
  | zero =>
    rw [forward,down_empty h hm hn,z]
    split <;> omega
  | succ i =>
    have := ht i
    rw [forward,down_empty h hm hn,z,put]
    split <;> omega

/-- A zero-padded row has unchanged weight at the next cutoff. -/
theorem Fits.weight_succ (h : Fits n μ) : weight (n+1) μ = weight n μ := by
  simp [weight,sum_range_succ,h n le_rfl]

/-- The inverse within the interlacing windows, packaged as an
equivalence for arbitrary fixed neighbors. -/
def cellEquiv (μ ν : Row) (hm : Fits n μ) :
    ({κ : Row // Inter μ κ ∧ Inter ν κ} × ℕ) ≃ {τ : Row // Inter τ μ ∧ Inter τ ν} where
  toFun x := ⟨forward n μ ν x.1.val x.2,forward_inter x.1.property.1 x.1.property.2 _ _⟩
  invFun y := (⟨prior μ ν y.val,prior_inter y.property.1 y.property.2⟩,up μ ν y.val n)
  left_inv := by
    rintro ⟨⟨κ,h,g⟩,m⟩
    have e := backward_forward h g hm m
    have e₂ := congrArg Prod.snd e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) e₂
  right_inv y := Subtype.ext (forward_backward y.property.1 y.property.2 hm)

end SymFun.HookRibbon.Circular.PrefixSignature
