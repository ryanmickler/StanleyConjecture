import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Range

/-!
# Finite tests for two directed comparisons on the active disk

We check a strengthening of the last calculation of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the circular
complex*, unpublished `mixed_hook_tours.md` at `6a9e64d`, §6, Theorem 7,
"The local calculation on one disk". We use every diagram without
isolated chords, every planar exterior and every start. We need only
overlap of the ordered comparisons of any two winning patterns. There
is no choice of reduced word or assumption that the link is a cycle.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Small

/-- The ordered input names of a comparison. -/
abbrev Pair := ℕ × ℕ

/-- Read a permutation in one-line notation. Only indices below its
length matter in the application. -/
def read (w : List ℕ) (i : ℕ) := w[i]?.getD 0

/-- The two colours start at offsets h and 1-h, respectively. -/
def pos (h i : ℕ) := 2*i+h

/-- Exactly one end of chord j lies strictly inside chord i. -/
def crosses (X Y : ℕ → ℕ) (i j : ℕ) : Bool :=
  let inside := fun z => decide (min (X i) (Y i) < z ∧ z < max (X i) (Y i))
  inside (X j) != inside (Y j)

/-- Check distinct pairs in one order only. -/
def planar (n : ℕ) (X Y : ℕ → ℕ) : Bool :=
  (List.range n).all fun i => (List.range i).all fun j => !(crosses X Y i j)

/-- The nonisolated input names on a disk with n chords. -/
def active (n : ℕ) (X Y : ℕ → ℕ) :=
  (List.range n).filter fun i => (List.range n).any (crosses X Y i)

/-- Swap the partners at a comparison. -/
def flip (p : Pair) (i : ℕ) := if i = p.1 then p.2 else if i = p.2 then p.1 else i

/-- The allowed endpoint orders for a comparison before or after the join. -/
def allowed (X Y : ℕ → ℕ) (p : Pair) (early : Bool) : Bool :=
  let a := decide (X p.1 < Y p.1)
  let b := decide (X p.2 < Y p.2)
  if early then
    decide (X p.1 < X p.2) && (!b || a) && (a != b || decide (Y p.1 < Y p.2))
  else
    decide (Y p.1 < Y p.2) && (!a || b) && (a != b || decide (X p.1 < X p.2))

/-- Enumerate each ordered comparison once, independent of the choice
of square. -/
def letters (n : ℕ) (X Y : ℕ → ℕ) : List Pair :=
  ((List.range n).product (List.range n)).filter fun p =>
    allowed X Y p true || allowed X Y p false

/-- The partners after two switches, in chronological order. -/
def act (q : Pair × Pair) (i : ℕ) := flip q.2 (flip q.1 i)

/-- Check the prescribed half at the join at the four names that can
move, using m for the action before the join. -/
def blocks (X Y : ℕ → ℕ) (q : Pair × Pair) (m : ℕ → ℕ) : Bool :=
  [q.1.1,q.1.2,q.2.1,q.2.2].all fun i =>
    decide (X (m i) < Y (m i)) == decide (X i < Y (act q i))

/-- The three possible placements of the two comparisons relative to
the join, with the half test for that placement. -/
def placements (X Y : ℕ → ℕ) (q : Pair × Pair) : Bool :=
  (allowed X Y q.1 true &&
    ((allowed X Y q.2 true && blocks X Y q (act q)) ||
     (allowed X Y q.2 false && blocks X Y q (flip q.1)))) ||
  (allowed X Y q.1 false && allowed X Y q.2 false && blocks X Y q id)

/-- A common name, without regard to the direction of a comparison. -/
def incident (p q : Pair) : Bool :=
  p.1 == q.1 || p.1 == q.2 || p.2 == q.1 || p.2 == q.2

/-- In the disjoint case require at most three nonisolated chords after
each single switch. -/
def singles (n : ℕ) (X Y : ℕ → ℕ) (q : Pair × Pair) : Bool :=
  incident q.1 q.2 ||
    (decide ((active n X (Y ∘ flip q.1)).length ≤ 3) &&
     decide ((active n X (Y ∘ flip q.2)).length ≤ 3))

/-- All pairs satisfying the endpoint, join and planarity checks. -/
def options (n : ℕ) (X Y : ℕ → ℕ) :=
  let ps := letters n X Y
  (ps.product ps).filter fun q =>
    placements X Y q && planar n X (Y ∘ act q) && singles n X Y q

/-- Rooted orbit through n inputs, starting with the specified input. -/
def walk (f : ℕ → ℕ) (root : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => root :: walk f (f root) k

/-- A full orbit cannot return to 0 before step n. This test is
independent of the root. -/
def complete (n : ℕ) (r : ℕ → ℕ) (q : Pair × Pair) : Bool :=
  let f := r ∘ act q
  !(walk f (f 0) (n-1)).contains 0

/-- The second contact uses the names after the first switch. The map
r takes an original input to the return from its original partner. -/
def wins (n : ℕ) (r : ℕ → ℕ) (root : ℕ) (q : Pair × Pair) : Bool :=
  let L := walk (r ∘ act q) root n
  decide (L.idxOf q.1.1 < L.idxOf q.1.2) &&
    decide (L.idxOf (flip q.1 q.2.1) < L.idxOf (flip q.1 q.2.2))

/-- Require a common directed comparison for any two winners. -/
def overlap (qs : List (Pair × Pair)) : Bool :=
  qs.all fun q => qs.all fun t =>
    q.1 == t.1 || q.1 == t.2 || q.2 == t.1 || q.2 == t.2

/-- Planar exteriors are listed in Y order. -/
def returns (n h : ℕ) :=
  (List.range n).permutations'.filter fun s =>
    planar n (pos h ∘ read s) (pos (1-h))

/-- The return corresponding to w and s sends i to the X name at
the end of the exterior arc from Y of rank w(i). -/
def diagram (n h : ℕ) (w : List ℕ) : Bool :=
  let X := pos h
  let Y := pos (1-h) ∘ read w
  let qs := options n X Y
  !((List.range n).all fun i => (List.range n).any (crosses X Y i)) ||
    overlap qs ||
    (returns n h).all fun s =>
      let r := read s ∘ read w
      let full := qs.filter (complete n r)
      overlap full || (List.range n).all fun root =>
        overlap (full.filter (wins n r root))

/-- All input permutations for a given size and colour order. -/
def check (n h : ℕ) : Bool :=
  (List.range n).permutations'.all (diagram n h)

end SymFun.HookRibbon.Circular.Tours.LargeLink.Small
