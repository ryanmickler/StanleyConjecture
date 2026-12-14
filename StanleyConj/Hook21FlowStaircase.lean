import StanleyConj.Hook21FlowTriangulation

/-!
# The staircase triangulation of the product of simplices

The noncrossing faces give a triangulation for every n. Its inverse
margin map is the table of interval overlaps. Uniqueness follows because
every southwest rectangle has total equal to the smaller cumulative
margin. This gives an explicit choice for the triangulation in Mickler's
open-face expansion, including the empty face.
-/

noncomputable section
open Finset

namespace MacdonaldFlow.Hook

variable {n : ℕ}

/-- The edges form a chain in the product order on lattice boxes. -/
def StaircaseFace (S : Finset (Box n)) : Prop :=
  ∀ i j k l : Fin n, i < k → l < j → (i,j) ∈ S → (k,l) ∉ S

/-- Sum of the first h entries, extended constantly past n. -/
def prefixSum (v : Fin n → ℝ) (h : ℕ) :=
  ∑ i ∈ range h, if hi : i < n then v ⟨i,hi⟩ else 0

/-- A nonnegative margin gives increasing cuts of the interval. -/
theorem prefixSum_mono {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) : Monotone (prefixSum v) := by
  exact fun _ _ hab => sum_le_sum_of_subset_of_nonneg (range_mono hab)
    (fun i _ _ => by split <;> simp [hv])

/-- The last cut is at the total mass. -/
theorem prefixSum_total (v : Fin n → ℝ) : prefixSum v n = ∑ i, v i := by
  unfold prefixSum
  rw [← Fin.sum_univ_eq_sum_range]
  simp

/-- A single interval has the prescribed length. -/
theorem prefixSum_step (v : Fin n → ℝ) (i : Fin n) :
    prefixSum v (i.val+1) - prefixSum v i.val = v i := by
  simp [prefixSum,sum_range_succ]

/-- Sum consecutive differences along a finite row or column. -/
private theorem telescope (f : ℕ → ℝ) :
    ∑ i : Fin n, (f (i.val+1) - f i.val) = f n - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i) n, sum_range_sub]

/-- Mixed first difference of the minimum of the two cumulative sums.
This is the length of the intersection of intervals i and j. -/
def overlap (m : Pair n ℝ) (e : Box n) : ℝ :=
  let R := prefixSum m.1
  let C := prefixSum m.2
  let i := e.1.val
  let j := e.2.val
  (min (R (i+1)) (C (j+1)) - min (R i) (C (j+1))) -
    (min (R (i+1)) (C j) - min (R i) (C j))

/-- A nonnegative table on a staircase face with the prescribed margins. -/
theorem overlap_spec (m : Pair n ℝ) (hm : InCone m) :
    (∀ e, 0 ≤ overlap m e) ∧ StaircaseFace (support (overlap m)) ∧ boundary (overlap m) = m := by
  have hr := prefixSum_mono hm.1
  have hc := prefixSum_mono hm.2.1
  have ht : prefixSum m.1 n = prefixSum m.2 n := by rw [prefixSum_total,prefixSum_total,hm.2.2]
  have h0 : prefixSum m.1 0 = 0 := by simp [prefixSum]
  have h1 : prefixSum m.2 0 = 0 := by simp [prefixSum]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,j⟩
    have := hr (Nat.le_succ i.val)
    have := hc (Nat.le_succ j.val)
    simp only [overlap,min_def]
    split_ifs <;> linarith
  · intro i j k l hik hlj hij hkl
    rw [mem_support] at hij hkl
    have h := hr (show i.val+1 ≤ k.val from hik)
    have g := hc (show l.val+1 ≤ j.val from hlj)
    have := hr (Nat.le_succ i.val)
    have := hc (Nat.le_succ l.val)
    have := hc (Nat.le_succ j.val)
    have := hr (Nat.le_succ k.val)
    rcases le_total (prefixSum m.1 (i.val+1)) (prefixSum m.2 j.val) with h'|h'
    · simp only [overlap,min_def] at hij
      split_ifs at hij <;> linarith
    · simp only [overlap,min_def] at hkl
      split_ifs at hkl <;> linarith
  · apply Prod.ext
    · funext i
      change (∑ j, overlap m (i,j)) = m.1 i
      unfold overlap
      rw [telescope (fun j => min (prefixSum m.1 (i.val+1)) (prefixSum m.2 j) -
        min (prefixSum m.1 i.val) (prefixSum m.2 j))]
      rw [← ht,h1,min_eq_left (hr i.isLt),min_eq_left (hr i.isLt.le),
        min_eq_right (h0 ▸ hr (Nat.zero_le (i.val+1)) : (0 : ℝ) ≤ _),
        min_eq_right (h0 ▸ hr (Nat.zero_le i.val) : (0 : ℝ) ≤ _),sub_self,sub_zero,prefixSum_step]
    · funext j
      change (∑ i, overlap m (i,j)) = m.2 j
      simp only [overlap]
      rw [sum_sub_distrib,telescope (fun i => min (prefixSum m.1 i) (prefixSum m.2 (j.val+1))),
        telescope (fun i => min (prefixSum m.1 i) (prefixSum m.2 j.val))]
      rw [ht,h0,min_eq_right (hc j.isLt),min_eq_right (hc j.isLt.le),
        min_eq_left (h1 ▸ hc (Nat.zero_le (j.val+1)) : (0 : ℝ) ≤ _),
        min_eq_left (h1 ▸ hc (Nat.zero_le j.val) : (0 : ℝ) ≤ _),sub_zero,sub_zero,prefixSum_step]

/-- The two rectangular complements cannot both contain positive
entries. Hence the smaller cumulative margin gives the rectangle sum. -/
theorem sum_rectangle {T : Box n → ℝ} (ht : ∀ e, 0 ≤ T e)
    (hs : StaircaseFace (support T)) (i j : Fin n) :
    ∑ a ∈ Iic i, ∑ b ∈ Iic j, T (a,b) =
      min (∑ a ∈ Iic i, (boundary T).1 a) (∑ b ∈ Iic j, (boundary T).2 b) := by
  simp only [boundary]
  have hr : ∑ a ∈ Iic i, ∑ b ∈ Iic j, T (a,b) ≤ ∑ a ∈ Iic i, ∑ b, T (a,b) :=
    sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => ht (a,b))
  have hc : ∑ b ∈ Iic j, ∑ a ∈ Iic i, T (a,b) ≤ ∑ b ∈ Iic j, ∑ a, T (a,b) :=
    sum_le_sum fun b _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => ht (a,b))
  refine le_antisymm (le_min hr (by rw [sum_comm]; exact hc)) ?_
  by_cases h : ∃ a b, a ≤ i ∧ j < b ∧ 0 < T (a,b)
  · obtain ⟨a,b,ha,hb,hp⟩ := h
    refine (min_le_right _ _).trans_eq ?_
    rw [sum_comm (s := Iic i)]
    symm
    refine sum_congr rfl fun d hd => sum_subset (subset_univ _) fun c _ hci => ?_
    exact le_antisymm (le_of_not_gt fun hq =>
      hs a b c d (lt_of_le_of_lt ha (lt_of_not_ge (mt mem_Iic.mpr hci)))
        (lt_of_le_of_lt (mem_Iic.mp hd) hb) ((mem_support _ _).mpr hp)
        ((mem_support _ _).mpr hq)) (ht _)
  · refine (min_le_left _ _).trans_eq ?_
    symm
    refine sum_congr rfl fun a ha => sum_subset (subset_univ _) fun b _ hb => ?_
    exact le_antisymm (le_of_not_gt fun hp =>
      h ⟨a,b,mem_Iic.mp ha,lt_of_not_ge (mt mem_Iic.mpr hb),hp⟩) (ht _)

/-- Equality of all cumulative sums determines the entries. -/
theorem entries_of_prefix {f g : Fin n → ℝ}
    (h : ∀ i, ∑ a ∈ Iic i, f a = ∑ a ∈ Iic i, g a) (i : Fin n) : f i = g i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hi : i ∈ Iic i := mem_Iic.mpr le_rfl
    have he : ∑ a ∈ (Iic i).erase i, f a = ∑ a ∈ (Iic i).erase i, g a :=
      sum_congr rfl fun a ha => ih a (lt_of_le_of_ne (mem_Iic.mp (mem_erase.mp ha).2)
        (mem_erase.mp ha).1)
    have hh := h i
    rw [← sum_erase_add _ _ hi,← sum_erase_add _ g hi,he] at hh
    exact add_left_cancel hh

open Classical in
/-- The staircase triangulation of Mickler's cone in every size.
Its real partition property implies the integral one by the network
integrality theorem in `Hook21FlowTriangulation`. -/
def staircase (n : ℕ) : Triangulation n where
  faces := univ.filter StaircaseFace
  subface := by
    intro F G h hG
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact fun i j k l hik hlj hij hkl =>
      (mem_filter.mp hG).2 i j k l hik hlj (h hij) (h hkl)
  partition := by
    intro m hm
    obtain ⟨ht,hs,hb⟩ := overlap_spec m hm
    refine ⟨overlap m,⟨ht,mem_filter.mpr ⟨mem_univ _,hs⟩,hb⟩,?_⟩
    rintro T ⟨ht',hs',hb'⟩
    funext ⟨a,b⟩
    apply entries_of_prefix (f := fun j => T (a,j)) (g := fun j => overlap m (a,j)) _ b
    intro j
    apply entries_of_prefix (f := fun i => ∑ d ∈ Iic j, T (i,d))
      (g := fun i => ∑ d ∈ Iic j, overlap m (i,d)) _ a
    intro i
    rw [sum_rectangle ht' (mem_filter.mp hs').2, sum_rectangle ht hs,hb,hb']

end MacdonaldFlow.Hook
