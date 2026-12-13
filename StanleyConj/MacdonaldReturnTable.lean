import Mathlib

/-!
# Capacitated return tables

The cut inequalities in *Checking the projected polytope and computing
Macdonald pairings*, `notes/bdd_flow_examples.md` at `99aefe1`, §1,
Proposition 1, are sufficient for the existence of a real return table.
Here we prove the table criterion directly by minimizing the sum of squared
margin errors. At a minimum, the rows with a deficit and columns with a
surplus determine a saturated cut, contradicting the cut inequality unless
all margins are correct. The argument also works for rectangular tables.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Table

variable {I J : Type} [Fintype I] [Fintype J]

/-- The return flow sent by a row. -/
def row (f : I × J → ℝ) (i : I) := ∑ j, f (i, j)

/-- The return flow received by a column. -/
def col (f : I × J → ℝ) (j : J) := ∑ i, f (i, j)

/-- A table with entries between zero and the common capacity s. -/
def tables (I J : Type) (s : ℝ) : Set (I × J → ℝ) :=
  Set.Icc 0 (fun _ => s)

/-- The cut inequalities for a table with prescribed row sums r and column
sums c. The cut sends flow from A into the complement of B. -/
def Cuts (s : ℝ) (r : I → ℝ) (c : J → ℝ) : Prop :=
  ∀ (A : Finset I) (B : Finset J),
    ∑ i ∈ A, r i - ∑ j ∈ B, c j ≤ s * A.card * (Fintype.card J - (B.card : ℝ))

variable [DecidableEq I] [DecidableEq J]
variable {s : ℝ} {f : I × J → ℝ}

/-- Subtracting margin sums cancels the rectangle A × B. -/
private lemma cut_identity (f : I × J → ℝ) (A : Finset I) (B : Finset J) :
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
/-- The full capacity of the rectangle from A to the complement of B. -/
private lemma rectangle (s : ℝ) (A : Finset I) (B : Finset J) :
    ∑ _i ∈ A, ∑ _j ∈ Bᶜ, s = s * A.card * (Fintype.card J - (B.card : ℝ)) := by
  simp only [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ B)]
  ring

/-- Every bounded nonnegative table satisfies the cut inequalities. -/
theorem cuts_of_mem (hf : f ∈ tables I J s) : Cuts s (row f) (col f) := by
  intro A B
  rw [cut_identity, ← rectangle]
  exact (sub_le_self _ (sum_nonneg fun i _ => sum_nonneg fun j _ => hf.1 (i, j))).trans
    (sum_le_sum fun i _ => sum_le_sum fun j _ => hf.2 (i, j))

/-- The total squared error between the actual and requested margins. -/
private def error (r : I → ℝ) (c : J → ℝ) (f : I × J → ℝ) : ℝ :=
  ∑ i, (r i - row f i)^2 + ∑ j, (c j - col f j)^2

/-- Changing one coordinate in a sum of squares changes just its summand. -/
private lemma change_square (v : I → ℝ) (i : I) (t : ℝ) :
    ∑ k, (v k - if k = i then t else 0)^2 = ∑ k, (v k)^2 + t^2 - 2 * t * v i := by
  have h (k : I) : (v k - if k = i then t else 0)^2 =
      (v k)^2 + if k = i then t^2 - 2 * t * v i else 0 := by
    split_ifs with hk
    · subst k
      ring
    · simp
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

variable {r : I → ℝ} {c : J → ℝ}

/-- At a minimum, a permitted increment t at (i,j) cannot decrease the error.
The resulting inequality controls the sign of the sum of the two deficits. -/
private lemma perturb_entry (hf : f ∈ tables I J s)
    (hmin : ∀ g ∈ tables I J s, error r c f ≤ error r c g)
    (i : I) (j : J) (t : ℝ) (ht : f (i, j) + t ∈ Set.Icc 0 s) :
    0 ≤ t * (t - ((r i - row f i) + (c j - col f j))) := by
  let g (p : I × J) := f p + if p = (i, j) then t else 0
  have hg (p : I × J) : g p ∈ Set.Icc 0 s := by
    by_cases hp : p = (i, j)
    · simpa [g, hp] using ht
    · simpa [g, hp] using (show f p ∈ Set.Icc 0 s from ⟨hf.1 p, hf.2 p⟩)
  have hr (k : I) : r k - row g k = r k - row f k - if k = i then t else 0 := by
    by_cases h : k = i <;> simp [g, row, sum_add_distrib, h, ← sub_sub]
  have hc (k : J) : c k - col g k = c k - col f k - if k = j then t else 0 := by
    by_cases h : k = j <;> simp [g, col, sum_add_distrib, h, ← sub_sub]
  have h := hmin g ⟨fun p => (hg p).1, fun p => (hg p).2⟩
  unfold error at h
  simp only [hr, hc] at h
  rw [change_square (fun k => r k - row f k) i t, change_square (fun k => c k - col f k) j t] at h
  linarith

/-- At a minimum, a positive combined deficit forces saturation and a negative
one forces a zero entry. A sufficiently small change would otherwise help. -/
private lemma entry_at_min (hf : f ∈ tables I J s)
    (hmin : ∀ g ∈ tables I J s, error r c f ≤ error r c g) (i : I) (j : J) :
    let d := r i - row f i + (c j - col f j)
    (0 < d → f (i, j) = s) ∧ (d < 0 → f (i, j) = 0) := by
  intro d
  have hl : 0 ≤ f (i, j) := hf.1 _
  have hu : f (i, j) ≤ s := hf.2 _
  have h (t : ℝ) (ht : f (i, j) + t ∈ Set.Icc 0 s) : 0 ≤ t * (t - d) :=
    perturb_entry hf hmin i j t ht
  constructor
  · intro hd
    by_contra he
    let t := min (s - f (i, j)) (d / 2)
    have ht : 0 < t := lt_min (sub_pos.mpr (lt_of_le_of_ne hu he)) (by linarith)
    have h₁ : t ≤ s - f (i, j) := min_le_left _ _
    have h₂ : t ≤ d / 2 := min_le_right _ _
    exact (h t ⟨by linarith, by linarith⟩).not_gt
      (mul_neg_of_pos_of_neg ht (by linarith))
  · intro hd
    by_contra he
    let t := max (-f (i, j)) (d / 2)
    have ht : t < 0 := max_lt (neg_neg_of_pos (hl.lt_of_ne (Ne.symm he))) (by linarith)
    have h₁ : -f (i, j) ≤ t := le_max_left _ _
    have h₂ : d / 2 ≤ t := le_max_right _ _
    exact (h t ⟨by linarith, by linarith⟩).not_gt
      (mul_neg_of_neg_of_pos ht (by linarith))

/-- At the minimum take A to consist of rows below target and B of columns
above target. Saturation forces equality in the cut bound for the actual
margins. The requested cut bound therefore excludes every strict deficit
in A and every strict surplus in B. -/
private lemma margins_at_min (hf : f ∈ tables I J s)
    (hmin : ∀ g ∈ tables I J s, error r c f ≤ error r c g) (hc : Cuts s r c) :
    r ≤ row f ∧ col f ≤ c := by
  let A := univ.filter fun i => row f i < r i
  let B := univ.filter fun j => c j < col f j
  have hA (i : I) : i ∈ A ↔ row f i < r i := by simp [A]
  have hB (j : J) : j ∈ B ↔ c j < col f j := by simp [B]
  have hsat : ∑ i ∈ A, ∑ j ∈ Bᶜ, f (i, j) = ∑ _i ∈ A, ∑ _j ∈ Bᶜ, s := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    apply (entry_at_min hf hmin i j).1
    have hi' := (hA i).mp hi
    have hj' := mt (hB j).mpr (mem_compl.mp hj)
    linarith
  have hzero : ∑ i ∈ Aᶜ, ∑ j ∈ B, f (i, j) = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    apply (entry_at_min hf hmin i j).2
    have hi' := mt (hA i).mpr (mem_compl.mp hi)
    have hj' := (hB j).mp hj
    linarith
  have hcut := hc A B
  rw [← rectangle, ← hsat, ← sub_zero (∑ i ∈ A, ∑ j ∈ Bᶜ, f (i, j)), ← hzero,
    ← cut_identity] at hcut
  have ha (i : I) (hi : i ∈ A) := (hA i).mp hi
  have hb (j : J) (hj : j ∈ B) := (hB j).mp hj
  constructor
  · intro i
    by_contra! hi
    have hlt := sum_lt_sum_of_nonempty (show A.Nonempty from ⟨i, (hA i).mpr hi⟩) ha
    have hle := sum_le_sum fun j hj => (hb j hj).le
    linarith
  · intro j
    by_contra! hj
    have hlt := sum_lt_sum_of_nonempty (show B.Nonempty from ⟨j, (hB j).mpr hj⟩) hb
    have hle := sum_le_sum fun i hi => (ha i hi).le
    linarith

/-- For a nonnegative common capacity, equal totals and all cut inequalities
are necessary and sufficient for a real table with the prescribed margins. -/
theorem exists_iff (hs : 0 ≤ s) (r : I → ℝ) (c : J → ℝ) :
    (∃ f ∈ tables I J s, row f = r ∧ col f = c) ↔
      (∑ i, r i) = (∑ j, c j) ∧ Cuts s r c := by
  constructor
  · rintro ⟨f, hf, rfl, rfl⟩
    exact ⟨sum_comm, cuts_of_mem hf⟩
  · rintro ⟨htot, hc⟩
    have hne : (tables I J s).Nonempty := ⟨0, le_rfl, fun _ => hs⟩
    have hcont : Continuous (error r c) := by unfold error row col; fun_prop
    obtain ⟨f, hf, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
    obtain ⟨hr, hj⟩ := margins_at_min hf (fun _ hg => hmin hg) hc
    have htotal : ∑ i, row f i = ∑ j, col f j := sum_comm
    have h₁ := sum_le_sum (s := univ) (fun i _ => hr i)
    have h₂ := sum_le_sum (s := univ) (fun j _ => hj j)
    refine ⟨f, hf, funext fun i => Eq.symm ?_, funext fun j => ?_⟩
    · exact (sum_eq_sum_iff_of_le (s := univ) (fun k _ => hr k)).mp
        (by linarith) i (mem_univ i)
    · exact (sum_eq_sum_iff_of_le (s := univ) (fun k _ => hj k)).mp
        (by linarith) j (mem_univ j)

end MacdonaldFlow.Table
