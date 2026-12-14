import Mathlib

/-!
# Return tables with a common capacity

This module proves the cut criterion for a real table with prescribed row and column sums
and entries bounded by a common capacity, `MacdonaldFlow.Table.exists_iff`. In the
construction of the flow polytope of a triple this criterion replaces the return edges by
inequalities on the forward coordinates. `MacdonaldFlow.mem_polytope_iff_cuts` in
`MacdonaldFlowCuts` applies it.

**Objects.** Fix finite index sets I of rows and J of columns and a real number s, the
common capacity. A table is a function f : I × J → ℝ. Its row sums are
rowᵢ(f) := ∑_j f(i, j) (`MacdonaldFlow.Table.row f i`) and its column sums are
col_j(f) := ∑_i f(i, j) (`MacdonaldFlow.Table.col f j`). The set 𝒯_s
(`MacdonaldFlow.Table.tables I J s`) consists of the tables with every entry in the interval
[0, s]. For prescribed row sums r : I → ℝ and column sums c : J → ℝ, the cut inequality for a
set A of rows and a set B of columns is

  ∑_{i ∈ A} rᵢ − ∑_{j ∈ B} cⱼ ≤ s · |A| · (|J| − |B|).

The proposition `MacdonaldFlow.Table.Cuts s r c` says that these inequalities hold for all A
and B.

In the flow polytope of a triple, I and J are the n sinks and the n sources, r and c are
the sink and source margins of a forward flow, and a table in 𝒯_s is a **return table**. It
sends the flow back from the sinks to the sources along n² return edges of capacity s and so
completes the forward flow to a circulation.

**Main result.** `MacdonaldFlow.Table.exists_iff`: if s ≥ 0, a table in 𝒯_s with row sums r
and column sums c exists if and only if r and c have the same total and the cut inequalities
hold. The two index sets may have different sizes.

**Proof.** Necessity is `MacdonaldFlow.Table.cuts_of_mem`. For sufficiency take a table in
the compact set 𝒯_s that minimizes the sum of the squared differences between its margins and
r and c. Let A be the set of rows whose sum is below its target and B
the set of columns whose sum is above its target. At the minimum every entry in A × Bᶜ
equals s and every entry in Aᶜ × B is zero, so the margins of the table attain equality
in the cut bound for (A, B). The cut inequality for r and c then shows that A and B are
empty, and equal totals give equality of all margins. The proof does not use the
max-flow min-cut theorem.

**Sources.** The cut inequalities are Proposition 1 of the note *Checking the projected
polytope and computing Macdonald pairings*, `bdd_flow_examples.md`, §1, on the unpushed
branch `codex/bdd-circular-lattice` (commit `99aefe1`). That note proves sufficiency by
max-flow min-cut. On this branch the return table is defined in
`notes/inprogress/macdonald_flow_polytope/flow_polytopes_and_positivity.md`, §1,
"The three sets of data".
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Table

variable {I J : Type} [Fintype I] [Fintype J]

/-- The row sum rowᵢ(f) := ∑_j f(i, j) of a table f. In a return table this is the flow returned
from sink i. -/
def row (f : I × J → ℝ) (i : I) := ∑ j, f (i, j)

/-- The column sum col_j(f) := ∑_i f(i, j) of a table f. In a return table this is the flow
returned to source j. -/
def col (f : I × J → ℝ) (j : J) := ∑ i, f (i, j)

/-- The set 𝒯_s of tables I × J → ℝ with every entry in the interval [0, s]. -/
def tables (I J : Type) (s : ℝ) : Set (I × J → ℝ) :=
  Set.Icc 0 (fun _ => s)

/-- The cut inequalities for prescribed row sums r and column sums c with capacity s:
for every set A of rows and every set B of columns,
∑_{i ∈ A} rᵢ − ∑_{j ∈ B} cⱼ ≤ s · |A| · (|J| − |B|). The right side is the total capacity
of the rectangle A × Bᶜ, through which the rows in A must send everything that the columns
in B do not receive. -/
def Cuts (s : ℝ) (r : I → ℝ) (c : J → ℝ) : Prop :=
  ∀ (A : Finset I) (B : Finset J),
    ∑ i ∈ A, r i - ∑ j ∈ B, c j ≤ s * A.card * (Fintype.card J - (B.card : ℝ))

variable [DecidableEq I] [DecidableEq J]
variable {s : ℝ} {f : I × J → ℝ}

/-- For any table f and sets A of rows and B of columns, the sum of the row sums over A
minus the sum of the column sums over B equals the total of f on A × Bᶜ minus its total on
Aᶜ × B. The entries in A × B cancel. -/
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
/-- The constant s summed over the rectangle A × Bᶜ equals s · |A| · (|J| − |B|). -/
private lemma rectangle (s : ℝ) (A : Finset I) (B : Finset J) :
    ∑ _i ∈ A, ∑ _j ∈ Bᶜ, s = s * A.card * (Fintype.card J - (B.card : ℝ)) := by
  simp only [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ B)]
  ring

/-- Necessity of the cut inequalities: the row and column sums of a table with entries in
[0, s] satisfy the cut inequalities with capacity s. -/
theorem cuts_of_mem (hf : f ∈ tables I J s) : Cuts s (row f) (col f) := by
  intro A B
  rw [cut_identity, ← rectangle]
  exact (sub_le_self _ (sum_nonneg fun i _ => sum_nonneg fun j _ => hf.1 (i, j))).trans
    (sum_le_sum fun i _ => sum_le_sum fun j _ => hf.2 (i, j))

/-- The total squared error of a table f against prescribed row sums r and column sums c:
∑_i (rᵢ − rowᵢ(f))² + ∑_j (cⱼ − col_j(f))². -/
private def error (r : I → ℝ) (c : J → ℝ) (f : I × J → ℝ) : ℝ :=
  ∑ i, (r i - row f i)^2 + ∑ j, (c j - col f j)^2

/-- Subtracting t from the i-th coordinate of a vector v changes the sum of squares by
t² − 2 t vᵢ. -/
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

/-- Let f minimize the squared error over 𝒯_s. If adding t to the entry at (i, j) keeps it in
[0, s], then t · (t − d) ≥ 0, where d is the sum of the row deficit rᵢ − rowᵢ(f) and the
column deficit cⱼ − col_j(f). -/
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

/-- Let f minimize the squared error over 𝒯_s, and let d be the sum of the row deficit at i and
the column deficit at j. If d > 0 then f(i, j) = s, and if d < 0 then f(i, j) = 0. Otherwise a
small change of the entry would decrease the error. -/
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

/-- Let f minimize the squared error over 𝒯_s and assume that r and c satisfy the cut
inequalities. Then rᵢ ≤ rowᵢ(f) for every row i and col_j(f) ≤ cⱼ for every column j. Take A to
be the set of rows i with rowᵢ(f) < rᵢ and B the set of columns j with col_j(f) > cⱼ. By
`entry_at_min` the entries of f are equal to s on A × Bᶜ and to 0 on Aᶜ × B, so the margins of
f attain equality in the cut bound for (A, B). The cut inequality for r and c then shows that
A and B are empty. -/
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

/-- The cut criterion for return tables. Let s ≥ 0, and let r : I → ℝ and c : J → ℝ be
prescribed row and column sums. A table with entries in [0, s], row sums r and column sums
c exists if and only if ∑_i rᵢ = ∑_j cⱼ and the cut inequalities hold. The proof minimizes
the squared margin error over the compact set of tables. -/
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
