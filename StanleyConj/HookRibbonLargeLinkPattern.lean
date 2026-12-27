import StanleyConj.HookRibbonLargeLinkChords
import StanleyConj.HookRibbonLargeLinkOrbit

/-!
# The directed comparisons of a two-omission word

An alternative to changing reduced expressions in GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the circular
complex*, `mixed_hook_tours.md` at `6a9e64d`, §6 (unpublished). We retain
the two directed pairs of original names, in time order, and the square
of each omission. The first transposition changes which names arrive at
the second contact. The two transpositions also determine the completed
pairing and the halves. These are necessary tests only.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

/-- One omitted letter with its two original input names and the
flag that the letter precedes the join. -/
structure Letter where
  lo : ℕ
  hi : ℕ
  early : Bool

/-- The data of a site in the original word. -/
def letter {p : ℕ} (T : Finset (Site p)) (x : Site p) : Letter :=
  ⟨entry T x false,entry T x true,decide (time (localSite x) < p*p)⟩

namespace Letter

/-- The ordered pair identifying the comparison on a shortest line. -/
def names (u : Letter) := (u.lo,u.hi)

/-- The transposition at a chosen comparison of the original word. -/
def flip (u : Letter) : Perm ℕ := swap u.lo u.hi

/-- The action of the comparison on original names at the join. -/
def cut (u : Letter) : Perm ℕ := if u.early then u.flip else 1

/-- The two inputs of an omitted letter. -/
def pair (u : Letter) : Finset ℕ := {u.lo,u.hi}

/-- Necessary order constraints for an omitted letter of the shortest
word. Same-half comparisons respect both endpoint orders. In opposite
halves, the order at the join determines the square. -/
structure Allowed (V : Finset ℕ) (X Y : ℕ → ℕ) (u : Letter) : Prop where
  left : u.lo ∈ V
  right : u.hi ∈ V
  ne : u.lo ≠ u.hi
  first : u.early ∨ (X u.lo < Y u.lo ↔ X u.hi < Y u.hi) → X u.lo < X u.hi
  last : ¬ u.early ∨ (X u.lo < Y u.lo ↔ X u.hi < Y u.hi) → Y u.lo < Y u.hi
  before : u.early → X u.hi < Y u.hi → X u.lo < Y u.lo
  after : ¬ u.early → X u.lo < Y u.lo → X u.hi < Y u.hi

/-- At most three arcs interleave other arcs after this one
transposition. The condition will be used for disjoint omissions. -/
def Few (V : Finset ℕ) (X Y : ℕ → ℕ) (u : Letter) : Prop :=
  ∃ C : Finset ℕ, C.card ≤ 3 ∧ ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
    ¬ uncrossed (X i) (Y (u.flip i)) (X j) (Y (u.flip j)) → i ∈ C

end Letter

/-- Two letters in chronological order. -/
structure Pattern where
  first : Letter
  second : Letter

namespace Pattern

/-- Ordered comparisons present in the original word. -/
def names (q : Pattern) : Finset (ℕ × ℕ) := {q.first.names,q.second.names}

/-- Permutation of the output partners induced by two omissions. -/
def act (q : Pattern) (i : ℕ) := q.second.flip (q.first.flip i)

/-- Permutation induced at the join. -/
def middle (q : Pattern) (i : ℕ) := q.second.cut (q.first.cut i)

/-- The necessary endpoint and square tests for a two-omission
completion. `X` and `Y` give the original ends indexed by input. -/
structure Legal (V : Finset ℕ) (X Y : ℕ → ℕ) (q : Pattern) : Prop where
  left : q.first.Allowed V X Y
  right : q.second.Allowed V X Y
  time : q.second.early → q.first.early
  different : q.first.pair ≠ q.second.pair
  blocks : ∀ i ∈ V, X (q.middle i) < Y (q.middle i) ↔ X i < Y (q.act i)
  planar : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → uncrossed (X i) (Y (q.act i)) (X j) (Y (q.act j))
  disjoint : Disjoint q.first.pair q.second.pair →
    q.first.Few V X Y ∧ q.second.Few V X Y

/-- The rooted visit order. The map `r` sends an original input to
the return from its original output, before either name switch. -/
def visits (V : Finset ℕ) (r : ℕ → ℕ) (root : ℕ) (q : Pattern) :=
  itinerary V (r ∘ q.act) root

/-- The completed orbit visits all active inputs, and reaches the
earlier port first at both added contacts. -/
def Wins (V : Finset ℕ) (r : ℕ → ℕ) (root : ℕ) (q : Pattern) : Prop :=
  let L := q.visits V r root
  (∀ i ∈ V, i ∈ L) ∧
    L.idxOf q.first.lo < L.idxOf q.first.hi ∧
    L.idxOf (q.first.flip q.second.lo) < L.idxOf (q.first.flip q.second.hi)

/-- The test on active endpoints and the return. Two winning patterns
must use a common ordered comparison. -/
def Overlap (V : Finset ℕ) (X Y r : ℕ → ℕ) (root : ℕ) : Prop :=
  ∀ q t : Pattern, q.Legal V X Y → t.Legal V X Y → q.Wins V r root → t.Wins V r root →
    (q.names ∩ t.names).Nonempty

end Pattern

end SymFun.HookRibbon.Circular.Tours.LargeLink
