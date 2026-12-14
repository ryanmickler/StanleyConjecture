import StanleyConj.Hook21FlowTriangulation

/-!
# The staircase triangulation of ∇ₙ

Notation is as in `Hook21FlowPolytope` and `Hook21FlowTriangulation`. Draw the lattice square
E in French notation: the sink index i labels the rows, counted upward from the bottom row 0,
and the source index j labels the columns, counted to the right. The southwest rectangle of a
box (i,j) is the set of boxes (a,b) with a ≤ i and b ≤ j. A box (k,l) lies strictly northwest
of (i,j) when k > i and l < j.

A staircase face is a set of boxes no two of which lie strictly northwest of each other,
equivalently a chain in the product order on E. The staircase faces form a triangulation of ∇ₙ
in Lean's sense for every n, including the empty face (`staircase`). For m = (r,c) ∈ ∇ₙ, cut
the interval from 0 to Σᵢ rᵢ into consecutive pieces of lengths r₀, …, r_{n−1}, and cut it
again into pieces of lengths c₀, …, c_{n−1}. The table whose entry at (i,j) is the length of
the intersection of the i-th piece of the first cut with the j-th piece of the second
(`overlap`) is supported on a staircase face and has margins m. It is the only such table:
for a nonnegative table on a staircase face, the sum over each southwest rectangle is the
smaller of the two corresponding cumulative margins (`sum_rectangle`), and these sums
determine the entries.

The triangulation gives an explicit case of the open-face expansion `thm:triexpansion` of
Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*, unpublished manuscript
`hidden_structure_2/wall_factorization.tex`, version of 5 September 2026 (Git blob
`01e14a87271fab179fea2e302f5acce9b64ee76a`, commit `340f07f6`). This is the staircase
triangulation of a product of two simplices. We have not checked a published source for it,
so none is cited. By §3 of Kálmán and Postnikov, *Root polytopes, Tutte polynomials, and a
duality theorem for bipartite graphs*, Proc. Lond. Math. Soc. 114 (2017), in the numbering of
arXiv:1602.04449v1, all maximal simplices of Q_G have the same volume, so all triangulations
of Q_{K_{n,n}} have the same number of maximal simplices; by their Theorem 3.10 they also have
the same h-vector. The proofs here are ours.
-/

noncomputable section
open Finset

namespace MacdonaldFlow.Hook

variable {n : ℕ}

/-- A set S of boxes is a staircase face when no box (k,l) of S lies strictly northwest of a
box (i,j) of S, that is, with i < k and l < j. Equivalently S is a chain in the product order
on E. -/
def StaircaseFace (S : Finset (Box n)) : Prop :=
  ∀ i j k l : Fin n, i < k → l < j → (i,j) ∈ S → (k,l) ∉ S

/-- The prefix sum Σ_{i < h} vᵢ of the first h entries of v, for h ∈ ℕ. For h ≥ n it is the
total Σᵢ vᵢ. -/
def prefixSum (v : Fin n → ℝ) (h : ℕ) :=
  ∑ i ∈ range h, if hi : i < n then v ⟨i,hi⟩ else 0

/-- If v ≥ 0, the prefix sums of v increase with h. -/
theorem prefixSum_mono {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) : Monotone (prefixSum v) := by
  exact fun _ _ hab => sum_le_sum_of_subset_of_nonneg (range_mono hab)
    (fun i _ _ => by split <;> simp [hv])

/-- The prefix sum at h = n is the total Σᵢ vᵢ. -/
theorem prefixSum_total (v : Fin n → ℝ) : prefixSum v n = ∑ i, v i := by
  unfold prefixSum
  rw [← Fin.sum_univ_eq_sum_range]
  simp

/-- The prefix sums at i + 1 and at i differ by vᵢ. -/
theorem prefixSum_step (v : Fin n → ℝ) (i : Fin n) :
    prefixSum v (i.val+1) - prefixSum v i.val = v i := by
  simp [prefixSum,sum_range_succ]

/-- A telescoping sum: Σ_{i < n} (f(i + 1) − f(i)) = f(n) − f(0). -/
private theorem telescope (f : ℕ → ℝ) :
    ∑ i : Fin n, (f (i.val+1) - f i.val) = f n - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i) n, sum_range_sub]

/-- The overlap table of a pair m = (r,c). Let R(h) and C(h) be the prefix sums of r and c.
The entry at (i,j) is
    min(R(i+1), C(j+1)) − min(R(i), C(j+1)) − min(R(i+1), C(j)) + min(R(i), C(j)).
When r ≥ 0 and c ≥ 0 this is the length of the intersection of the intervals [R(i), R(i+1)]
and [C(j), C(j+1)]. -/
def overlap (m : Pair n ℝ) (e : Box n) : ℝ :=
  let R := prefixSum m.1
  let C := prefixSum m.2
  let i := e.1.val
  let j := e.2.val
  (min (R (i+1)) (C (j+1)) - min (R i) (C (j+1))) -
    (min (R (i+1)) (C j) - min (R i) (C j))

/-- For m ∈ ∇ₙ the overlap table is nonnegative, is supported on a staircase face and has
margins m. -/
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

/-- Let T ≥ 0 be a real table supported on a staircase face, with ∂T = (r,c). Then for each
box (i,j) the sum of T over the southwest rectangle of (i,j) is the smaller of the cumulative
sums Σ_{a ≤ i} r_a and Σ_{b ≤ j} c_b. Positive entries of T in rows a ≤ i east of column j and
in columns b ≤ j north of row i cannot both occur, since one would lie strictly northwest of
the other. -/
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

/-- Two real vectors f and g on [n] with Σ_{a ≤ i} f(a) = Σ_{a ≤ i} g(a) for every i are
equal. -/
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
/-- The staircase triangulation of ∇ₙ, for every n. Its faces are the staircase faces, and the
table of m ∈ ∇ₙ is the overlap table. Uniqueness follows from `sum_rectangle` and
`entries_of_prefix`. By `Triangulation.mickler2026_open_face_lattice_partition` the tables
of integral points are integral. -/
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
