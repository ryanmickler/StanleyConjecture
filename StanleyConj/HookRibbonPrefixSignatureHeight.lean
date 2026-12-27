import StanleyConj.HookRibbonPrefixSignatureSquare
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Positive parts count strict chains

Section 2 of `prefix_count.md` at `6ea539c`. Both coordinates of a chain
increase strictly. We use the same pair of increasing maps as `BlockChain`
in `StanleyConj/HookRibbonInitialPrefixHeight.lean`, here in row and
column order without reference to any particular monomial ideal.
-/

namespace SymFun.HookRibbon.Circular.PrefixSignature

variable {n i j k : ℕ} {A : Square n}

/-- Height recurrence on the support of the array. -/
def height (A : Square n) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _+1, 0 => 0
  | i+1,j+1 => max (max (height A i (j+1)) (height A (i+1) j))
      (height A i j + if 0 < entry A i j then 1 else 0)
termination_by i j => i+j

/-- A chain of occupied sites in a northwest rectangle. -/
def StrictChain (A : Square n) (i j k : ℕ) : Prop :=
  ∃ r s : Fin k → Fin n, StrictMono r ∧ StrictMono s ∧
    (∀ z, (r z).val < i) ∧ (∀ z, (s z).val < j) ∧ ∀ z, 0 < A (r z) (s z)

/-- The empty chain fits in every rectangle. -/
theorem strictChain_zero (A : Square n) (i j : ℕ) : StrictChain A i j 0 :=
  ⟨Fin.elim0,Fin.elim0,fun z => Fin.elim0 z,fun z => Fin.elim0 z,
    fun z => Fin.elim0 z,fun z => Fin.elim0 z,fun z => Fin.elim0 z⟩

/-- A chain in a smaller rectangle is a chain in the larger one. -/
theorem StrictChain.mono {i' j' : ℕ} (h : StrictChain A i j k) (hi : i ≤ i') (hj : j ≤ j') :
    StrictChain A i' j' k := by
  obtain ⟨r,s,u,v,f,g,p⟩ := h
  exact ⟨r,s,u,v,fun z => (f z).trans_le hi,fun z => (g z).trans_le hj,p⟩

/-- Appending an index above all earlier ones preserves strict order. -/
theorem snoc_strict {r : Fin k → Fin n} {x : Fin n} (h : StrictMono r)
    (hx : ∀ z, r z < x) : StrictMono (Fin.snoc (α := fun _ => Fin n) r x) := by
  intro a b
  induction a using Fin.lastCases with
  | last => exact fun e => ((Fin.le_last b).not_gt e).elim
  | cast a =>
    induction b using Fin.lastCases with
    | last => intro _; simpa using hx a
    | cast b =>
      intro e
      simpa using h (Fin.castSucc_lt_castSucc_iff.mp e)

/-- Extend a smaller chain by the occupied southeast corner. -/
theorem StrictChain.append (h : StrictChain A i j k) (hi : i < n) (hj : j < n)
    (p : 0 < entry A i j) : StrictChain A (i+1) (j+1) (k+1) := by
  obtain ⟨r,s,u,v,f,g,q⟩ := h
  refine ⟨_,_,snoc_strict (x := ⟨i,hi⟩) u f,snoc_strict (x := ⟨j,hj⟩) v g,?_,?_,?_⟩
  · intro z
    induction z using Fin.lastCases with
    | last => simp
    | cast z => simpa using (f z).trans (Nat.lt_succ_self _)
  · intro z
    induction z using Fin.lastCases with
    | last => simp
    | cast z => simpa using (g z).trans (Nat.lt_succ_self _)
  · intro z
    induction z using Fin.lastCases with
    | last => simpa [entry,hi,hj] using p
    | cast z => simpa using q z

/-- A nonempty chain misses the last row or column unless it ends
at the corner, in which case deleting that site shrinks both bounds. -/
theorem StrictChain.split (h : StrictChain A (i+1) (j+1) (k+1)) :
    StrictChain A i (j+1) (k+1) ∨ StrictChain A (i+1) j (k+1) ∨
    StrictChain A i j k ∧ 0 < entry A i j := by
  obtain ⟨r,s,u,v,f,g,q⟩ := h
  by_cases hr : (r (Fin.last k)).val < i
  · exact .inl ⟨r,s,u,v,fun z => lt_of_le_of_lt (u.monotone (Fin.le_last z)) hr,g,q⟩
  by_cases hs : (s (Fin.last k)).val < j
  · exact .inr (.inl ⟨r,s,u,v,f,fun z => lt_of_le_of_lt (v.monotone (Fin.le_last z)) hs,q⟩)
  have ei := Nat.le_antisymm (Nat.le_of_lt_succ (f (Fin.last k))) (le_of_not_gt hr)
  have ej := Nat.le_antisymm (Nat.le_of_lt_succ (g (Fin.last k))) (le_of_not_gt hs)
  subst i j
  refine .inr (.inr ⟨⟨_,_,u.comp Fin.strictMono_castSucc,v.comp Fin.strictMono_castSucc,
    fun z => u (Fin.castSucc_lt_last z),fun z => v (Fin.castSucc_lt_last z),
    fun z => q z.castSucc⟩,?_⟩)
  simpa [entry] using q (Fin.last k)

/-- The height recurrence computes the maximum number of occupied sites
with both row and column strictly increasing. -/
theorem strictChain_iff (A : Square n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (k : ℕ) :
    StrictChain A i j k ↔ k ≤ height A i j := by
  match i,j,k with
  | _,_,0 => exact iff_of_true (strictChain_zero _ _ _) (Nat.zero_le _)
  | 0,_,k+1 =>
    rw [height]
    exact ⟨fun ⟨_,_,_,_,h,_⟩ => (Nat.not_lt_zero _ (h 0)).elim,by omega⟩
  | i+1,0,k+1 =>
    rw [height]
    exact ⟨fun ⟨_,_,_,_,_,h,_⟩ => (Nat.not_lt_zero _ (h 0)).elim,by omega⟩
  | i+1,j+1,k+1 =>
    have l : i ≤ n := by omega
    have r : j ≤ n := by omega
    have h := strictChain_iff A l hj (k+1)
    have g := strictChain_iff A hi r (k+1)
    rw [height]
    constructor
    · intro p
      rcases p.split with p|p|⟨p,m⟩
      · exact le_max_of_le_left (le_max_of_le_left (h.mp p))
      · exact le_max_of_le_left (le_max_of_le_right (g.mp p))
      · rw [ite_eq_left m]
        exact le_max_of_le_right (Nat.succ_le_succ ((strictChain_iff A l r k).mp p))
    · intro p
      rcases le_max_iff.mp p with e|e
      · rcases le_max_iff.mp e with e|e
        · exact (h.mpr e).mono (Nat.le_succ _) le_rfl
        · exact (g.mpr e).mono le_rfl (Nat.le_succ _)
      split at e
      next m => exact ((strictChain_iff A l r k).mpr (by omega)).append hi hj m
      next => exact ((strictChain_iff A l r (k+1)).mpr e).mono (Nat.le_succ _) (Nat.le_succ _)
termination_by i+j

/-- At every northwest rectangle the positive parts of the forward
row are exactly as numerous as a longest strict chain. -/
theorem tab_length (A : Square n) (i j : ℕ) : HasLength (tab A i j) (height A i j) := by
  match i,j with
  | 0,_ => simp [tab,height,HasLength]
  | i+1,0 => simp [tab,height,HasLength]
  | i+1,j+1 =>
    rw [tab.eq_3,height.eq_3]
    exact forward_length ((tab_inter A i (j+1)).2 j rfl) ((tab_inter A (i+1) j).1 i rfl)
      (tab_length A i (j+1)) (tab_length A (i+1) j) (tab_length A i j) n _
termination_by i+j

/-- Reading part k of the row detects a strict chain of length k+1. -/
theorem tab_pos_iff (A : Square n) (hi : i ≤ n) (hj : j ≤ n) (k : ℕ) :
    0 < tab A i j k ↔ StrictChain A i j (k+1) :=
  ((tab_length A i j) k).trans (strictChain_iff A hi hj _).symm

end SymFun.HookRibbon.Circular.PrefixSignature
