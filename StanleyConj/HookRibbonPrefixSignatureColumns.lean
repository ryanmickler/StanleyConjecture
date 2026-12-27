import StanleyConj.HookRibbonPrefixSignaturePair
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The columns of the two tableaux

Section 3 of `prefix_count.md` at `6ea539c`. Level h means a part
strictly greater than h, so the first nonempty level has index zero.
The minor row or column set at a level consists of the steps at which
the corresponding column grows. The diagonal counts for the positive
columns and for the complementary negative columns determine the chain.
-/

namespace SymFun.HookRibbon.Circular.PrefixSignature

open Finset

variable {n i j k h : ℕ} {r s : Row} {u : ℕ → Row}

/-- The column length at level h of the first n parts. -/
def level (n : ℕ) (r : Row) (h : ℕ) := ∑ i ∈ range n, if h < r i then 1 else 0

/-- The indicator sum for an initial segment. -/
theorem sum_below (hk : k ≤ n) : (∑ i ∈ range n, if i < k then 1 else 0) = k := by
  rw [← sum_filter]
  have eq : (range n).filter (· < k) = range k := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp [eq]

/-- The number of boxes in a column is bounded by the number of rows. -/
theorem level_le (n : ℕ) (r : Row) (h : ℕ) : level n r h ≤ n := by
  calc
    _ ≤ ∑ _ ∈ range n, 1 := sum_le_sum fun _ _ => by split <;> omega
    _ = _ := by simp

/-- A box belongs to a column exactly when the part in its row
exceeds the level. -/
theorem lt_level_iff (hr : Antitone r) (hi : i < n) :
    i < level n r h ↔ h < r i := by
  constructor
  · intro e
    by_contra! le
    have bound : level n r h ≤ i := by
      calc
        _ ≤ ∑ j ∈ range n, if j < i then 1 else 0 := by
          apply sum_le_sum
          intro j _
          by_cases l : j < i
          · simp only [ite_eq_left l]; split <;> omega
          have := hr (le_of_not_gt l)
          split_ifs <;> omega
        _ = _ := sum_below hi.le
    omega
  · intro e
    apply Nat.succ_le_iff.mp
    calc
      i+1 = ∑ j ∈ range n, if j < i+1 then 1 else 0 := (sum_below hi).symm
      _ ≤ level n r h := by
        apply sum_le_sum
        intro j _
        split
        next l => rw [ite_eq_left (e.trans_le (hr (Nat.le_of_lt_succ l)))]
        next => exact Nat.zero_le _

/-- The total size of the columns equals the weight of the partition. -/
theorem level_sum (hr : Antitone r) (n : ℕ) :
    ∑ h ∈ range (r 0), level n r h = weight n r := by
  unfold level weight
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_below (hr (Nat.zero_le i))

/-- Interlacing means a column gains either zero or one box. -/
theorem Inter.level_step (e : Inter r s) (n h : ℕ) :
    level n s h ≤ level n r h ∧ level n r h ≤ level n s h + 1 := by
  constructor
  · apply sum_le_sum
    intro i _
    have := (e i).2
    split_ifs <;> omega
  · cases n with
    | zero => simp [level]
    | succ n =>
      unfold level
      rw [sum_range_succ',sum_range_succ (fun i => if h < s i then 1 else 0)]
      have lt : (∑ i ∈ range n, if h < r (i+1) then 1 else 0) ≤
          ∑ i ∈ range n, if h < s i then 1 else 0 := by
        apply sum_le_sum
        intro i _
        have := (e i).1
        split_ifs <;> omega
      split_ifs <;> omega

/-- The labels of the boxes in one column, indexed from zero. -/
def letters (n : ℕ) (u : ℕ → Row) (h : ℕ) : Finset (Fin n) :=
  univ.filter fun i => level n (u i) h < level n (u (i.val+1)) h

/-- A column gains a box exactly at the steps in its label set. -/
theorem Chain.letter_step (c : Chain n u) (i : Fin n) (h : ℕ) :
    level n (u i) h + (if i ∈ letters n u h then 1 else 0) =
      level n (u (i.val+1)) h := by
  have := (c.step _ i.isLt).level_step n h
  simp only [letters,mem_filter,mem_univ,true_and]
  split <;> omega

/-- The count of column labels strictly before k. -/
def before (S : Finset (Fin n)) (k : ℕ) := (S.filter (fun i => i.val < k)).card

/-- Passing a single index adds one if and only if the label occurs. -/
theorem before_succ (S : Finset (Fin n)) (hk : k < n) :
    before S (k+1) = before S k + if (⟨k,hk⟩ : Fin n) ∈ S then 1 else 0 := by
  have e : S.filter (fun i => i.val < k+1) =
      (S.filter fun i => i.val < k) ∪ (S.filter fun i => i = ⟨k,hk⟩) := by
    ext i
    simp only [mem_filter,mem_union,Fin.ext_iff]
    by_cases hi : i ∈ S <;> simp only [hi,true_and,false_and,false_or]
    omega
  have d : Disjoint (S.filter fun i => i.val < k) (S.filter fun i => i = ⟨k,hk⟩) := by
    simp [Finset.disjoint_left]
    intro i _ hi _ eq
    subst i
    exact (Nat.lt_irrefl _ hi)
  rw [before,e,card_union_of_disjoint d,before]
  simp only [filter_eq']
  split <;> simp

/-- **Column counts.** The labels before k are precisely as numerous as
the parts above level h at step k. -/
theorem Chain.before_letters (c : Chain n u) (hk : k ≤ n) (h : ℕ) :
    before (letters n u h) k = level n (u k) h := by
  induction k with
  | zero => simp [before,c.zero,level]
  | succ k ih =>
    rw [before_succ _ hk,ih (by omega)]
    exact c.letter_step ⟨k,hk⟩ h

/-- At the final step, the length of the column gives the minor size. -/
theorem Chain.card_letters (c : Chain n u) (h : ℕ) :
    (letters n u h).card = level n (u n) h := by
  simpa [before] using c.before_letters le_rfl h

/-- Every partition in the chain decreases weakly. -/
theorem Chain.antitone (c : Chain n u) (hk : k ≤ n) : Antitone (u k) := by
  cases k with
  | zero => rw [c.zero]; exact antitone_const
  | succ k => exact (c.step k hk).antitone

/-- All entries through the last step are bounded by the first part
of the terminal partition. -/
theorem Chain.le_top (c : Chain n u) (hk : k ≤ n) (i : ℕ) : u k i ≤ u n 0 := by
  induction hk using Nat.decreasingInduction with
  | self => exact c.antitone le_rfl (Nat.zero_le _)
  | of_succ k hk ih => exact ((c.step k hk i).2).trans ih


/-- A complementary flag column has the complementary prefix counts. -/
theorem before_compl (S : Finset (Fin n)) (hk : k ≤ n) :
    before Sᶜ k + before S k = k := by
  induction k with
  | zero => simp [before]
  | succ k ih =>
    specialize ih (by omega)
    rw [before_succ _ hk,before_succ S hk]
    simp only [mem_compl]
    split_ifs <;> omega

/-- In a diagonal flag monomial the entry at column i uses a row
before k precisely when the column has more than i letters before k. -/
def flagCount (n : ℕ) (u : ℕ → Row) (k i : ℕ) :=
  ∑ h ∈ range (u n 0), if i < before (letters n u h) k then 1 else 0

/-- For the negative parts take the complementary row sets as in
the complementary minor identity. -/
def complementCount (n : ℕ) (u : ℕ → Row) (k i : ℕ) :=
  ∑ h ∈ range (u n 0), if i < before (letters n u h)ᶜ k then 1 else 0

/-- Positive diagonal counts recover each part of the partition. -/
theorem Chain.flagCount_eq (c : Chain n u) (hk : k ≤ n) (hi : i < k) :
    flagCount n u k i = u k i := by
  unfold flagCount
  simp only [c.before_letters hk,lt_level_iff (c.antitone hk) (hi.trans_le hk)]
  exact sum_below (c.le_top hk i)

/-- Complementary diagonal counts recover the reversed, shifted
negative partition. -/
theorem Chain.complementCount_eq (c : Chain n u) (hk : k ≤ n) (hi : i < k) :
    complementCount n u k i + u k (k-1-i) = u n 0 := by
  have lt : k-1-i < k := by omega
  rw [← c.flagCount_eq hk lt,complementCount,flagCount,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ range (u n 0), 1 := by
      apply sum_congr rfl
      intro h _
      have := before_compl (letters n u h) hk
      split_ifs <;> omega
    _ = _ := by simp

/-- The data extracted from the two blocks of diagonal flag monomials,
before undoing the determinant twist. -/
def shiftedCount (n : ℕ) (u v : ℕ → Row) (k i : ℕ) :=
  flagCount n u k i + complementCount n v k i

/-- **Reading a signed entry.** The diagonal prefix count equals the
signed entry plus the number of negative columns at the very top. -/
theorem SignedChain.shiftedCount_eq {s : ℕ → Signed} (c : SignedChain n s)
    (hk : k ≤ n) (hi : i < k) :
    (shiftedCount n (project positive n s) (project negative n s) k i : ℤ) =
      s k i + (project negative n s n 0 : ℤ) := by
  have p := project_chain positive (by intro x; funext j; simp [positive]) Between.pos_inter c
  have q := project_chain negative (by intro x; funext j; simp [negative]) Between.neg_inter c
  have eq := q.complementCount_eq hk hi
  have e := congrFun c.combine_project.symm k
  have val := congrFun e i
  rw [combine,min_eq_left hk,join,ite_eq_left hi] at val
  rw [shiftedCount,p.flagCount_eq hk hi]
  omega

/-- Prefix counts read from the two flag products, together with
the determinant shift. -/
def diagonalData {a b : ℕ} (w : Signatures a b) : ℕ × (ℕ → ℕ → ℕ) × (ℕ → ℕ → ℕ) :=
  (w.neg.rows (a+b+1) 0,shiftedCount (a+b+1) w.pos.rows w.neg.rows,
    shiftedCount (a+b+1) w.pos.cols w.neg.cols)

/-- A signed chain is determined by its two types of flag counts
added together, once the common shift is known. -/
theorem SignedChain.ext_counts {s t : ℕ → Signed} (c : SignedChain n s) (d : SignedChain n t)
    (e : project negative n s n 0 = project negative n t n 0)
    (z : shiftedCount n (project positive n s) (project negative n s) =
      shiftedCount n (project positive n t) (project negative n t)) : s = t := by
  have aux (k : ℕ) (hk : k ≤ n) : s k = t k := by
    funext i
    rcases lt_or_ge i k with hi|hi
    · have h := c.shiftedCount_eq hk hi
      rw [z,d.shiftedCount_eq hk hi,e] at h
      omega
    rw [c.pad k hk i hi,d.pad k hk i hi]
  funext k
  rcases le_total k n with l|l
  · exact aux k l
  rw [c.stop _ l,d.stop _ l,aux _ le_rfl]

/-- **Separation by the diagonal data.** Two different pairs of signed
chains cannot have both the same twist and the same two arrays of
diagonal prefix counts. -/
theorem diagonalData_injective (a b : ℕ) : Function.Injective (diagonalData (a := a) (b := b)) := by
  intro w w' e
  obtain ⟨top,rest⟩ := Prod.mk.inj e
  obtain ⟨l,r⟩ := Prod.mk.inj rest
  apply Signatures.ext
  · exact w.rowChain.ext_counts w'.rowChain top l
  · have t : w.neg.cols (a+b+1) 0 = w'.neg.cols (a+b+1) 0 := by
      rw [← w.neg.top,← w'.neg.top]
      exact top
    exact w.colChain.ext_counts w'.colChain t r

end SymFun.HookRibbon.Circular.PrefixSignature
