import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Filter

/-!
# The local sign tables for braid moves and consecutive equal swaps

GPT Astra 6.3, *Integral mixed differences for every hook by a shelling of
the circular complex*, `mixed_hook_tours.md` at `6a9e64d`, Theorem 7, §6,
"Word operations when the two sites are on one side". The tables are
also used in *A Boolean interval partition of the residual circular
complex*, `residual_tour.md` at `8709e14`, §5 (unpublished).

Each completion contributes one pair of signs, with multiplicities when
different completions have the same signs. These lemmas verify the local
changes to those signs. They do not show that the joined words are
related by the stated moves.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

/-- The two contact signs, with `true` for a positive comparison. -/
abbrev Signs := Bool × Bool

/-- The multiset of sign pairs on completing edges. -/
abbrev Table := Multiset Signs

/-- The two possible rows for the output `a` in `aba`. The numbers
`i,j,k` are the three visit priorities in incoming order. -/
def expanded (i j k : ℕ) : Table :=
  {(decide (i < j), decide (j < k)), (decide (i < k), decide (j < i))}

/-- The single row for the same output `a` in `bab`. -/
def contracted (i j k : ℕ) : Table :=
  {(decide (j < k), decide (i < k))}

/-- The braid replaces two edges with one. Counting only double positives
gives the same result because the first two priorities differ. -/
theorem braid_count (i j k : ℕ) (ne : i ≠ j) :
    (expanded i j k).count (true,true) = (contracted i j k).count (true,true) := by
  rcases lt_or_gt_of_ne ne with ij | ji
  · by_cases h : j < k
    · simp [expanded, contracted, ij, h, ij.trans h, not_lt.mpr ij.le]
    · simp [expanded, contracted, ij, h, not_lt.mpr ij.le]
  · by_cases h : i < k
    · simp [expanded, contracted, ji, h, ji.trans h, not_lt.mpr ji.le]
    · simp [expanded, contracted, ji, h, not_lt.mpr ji.le]

/-- The changes of sign table allowed by the word moves. A commutation
or a move of the join can change the order of the two contacts. A braid
acts separately for each of its possible outputs, using reversed
priorities and reflected positions for output `b`. -/
inductive Moves : Table → Table → Prop where
  | refl (s) : Moves s s
  | reverse (s) (a b : Bool) : Moves ((a,b) ::ₘ s) ((b,a) ::ₘ s)
  | braid (s) (i j k : ℕ) (ne : i ≠ j) : Moves (expanded i j k + s) (contracted i j k + s)
  | symm {s t} : Moves s t → Moves t s
  | trans {s t u} : Moves s t → Moves t u → Moves s u

/-- Applying any number of these local comparisons preserves the
number of completions with two positive signs. -/
theorem Moves.count {s t : Table} (h : Moves s t) :
    s.count (true,true) = t.count (true,true) := by
  induction h with
  | refl => rfl
  | reverse s a b => cases a <;> cases b <;> simp
  | braid s i j k ne => simp only [Multiset.count_add, braid_count i j k ne]
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b

/-- For a double swap with both omissions possible, the other two
completions have opposite signs at the alternative swaps. -/
def triangle (a b : Bool) : Table := {(a,a), (b,!a), (!b,!a)}

/-- If both equal swaps cannot be omitted together, either may be
omitted with either of the other two choices. The signs at each of
those choices agree for the two alternatives. -/
def square (a b c : Bool) : Table := {(a,b), (!a,b), (c,!b), (!c,!b)}

/-- The terminal sign tables in the double swap argument. -/
def DoubleSwap (t : Table) : Prop :=
  (∃ a b, t = triangle a b) ∨ (∃ a b c, t = square a b c)

/-- Each double swap table has exactly one positive completion. -/
theorem DoubleSwap.count {t : Table} (h : DoubleSwap t) :
    t.count (true,true) = 1 := by
  rcases h with ⟨a,b,rfl⟩ | ⟨a,b,c,rfl⟩
  · cases a <;> cases b <;> simp [triangle]
  · cases a <;> cases b <;> cases c <;> simp [square]

/-- A table obtained by recording the two signs for each edge has at
most one double positive exactly when such edges are unique. -/
theorem table_iff {α : Type*} (s : Finset α) (sign : α → Signs) :
    (s.val.map sign).count (true,true) ≤ 1 ↔
    ∀ x ∈ s, ∀ y ∈ s, sign x = (true,true) → sign y = (true,true) → x = y := by
  rw [Multiset.count_map]
  change (s.filter fun x => (true,true) = sign x).card ≤ 1 ↔ _
  simp only [Finset.card_le_one, Finset.mem_filter]
  constructor
  · exact fun h x hx y hy px py => h x ⟨hx,px.symm⟩ y ⟨hy,py.symm⟩
  · exact fun h x hx y hy => h x hx.1 y hy.1 hx.2.symm hy.2.symm

end SymFun.HookRibbon.Circular.Tours.LargeLink
