import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Range

/-!
# Canonical words on one disk in a large link

GPT Astra 6.3, *Integral mixed differences for every hook by a shelling of
the circular complex*, `mixed_hook_tours.md` at `6a9e64d`, §6, Theorem 7,
"The local calculation on one disk", and `check_mixed_hook_tours.py` at the
same revision. See also *A Boolean interval partition of the residual
circular complex*, `residual_tour.md` at `8709e14`, §§3–5 (unpublished).

The input `w` pairs X inputs with Y outputs. We allow both colour orders
and every possible pair, including the residual pair at vertex zero.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Disk

/-- The X input `i` belongs to the top half when its Y partner is earlier.
The offset `h` is 0 for X first and 1 for Y first. -/
def top (h : ℕ) (w : List ℕ) (i : ℕ) : Bool :=
  w[i]?.getD 0 < i + h

/-- Adjacent swaps putting the names in the target order. Once a name is
moved to its final position, continue on the remaining suffix. -/
def route (j : ℕ) (names : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => ((List.range (names.idxOf x)).reverse.map (j + ·)) ++
      route (j+1) (names.erase x) xs

/-- The words before and after the join, with the size of the top half. -/
structure Word where
  first : List ℕ
  second : List ℕ
  size : ℕ

/-- First put each half in decreasing order of Y output, then interleave
the two halves in decreasing order of Y output. -/
def canonical (h : ℕ) (w : List ℕ) : Word :=
  let names := List.range w.length
  let final := names.reverse.map w.idxOf
  let left := final.filter (top h w)
  let join := left ++ final.filter (fun i => !(top h w i))
  ⟨route 0 names join, route 0 join final, left.length⟩

/-- A chord diagram is planar when no chord has exactly one end in
the interior of another. -/
def planar (h : ℕ) (w : List ℕ) : Bool :=
  let ends := w.zipIdx.map fun (j,i) => (2*i+h, 2*j+1-h)
  ends.all fun (a,b) =>
    let inside := fun x => decide (min a b < x ∧ x < max a b)
    ends.all fun (c,d) => inside c == inside d

/-- Interleaving of two chords named by their X inputs. -/
def crosses (h : ℕ) (w : List ℕ) (i j : ℕ) : Bool :=
  let a := 2*i+h
  let b := 2*(w[i]?.getD 0)+1-h
  let inside := fun x => decide (min a b < x ∧ x < max a b)
  inside (2*j+h) != inside (2*(w[j]?.getD 0)+1-h)

/-- Test that every chord meets another. For six chords also check that
each block of three consecutive X inputs meets its complement. These
necessary conditions suffice in place of testing full connectivity. -/
def unseparated (h : ℕ) (w : List ℕ) : Bool :=
  let names := List.range w.length
  names.all (fun i => names.any (crosses h w i)) &&
    (w.length != 6 || (List.range 3).all fun k =>
      let inside := fun i => decide (k ≤ i ∧ i < k+3)
      names.any fun i => names.any fun j =>
        inside i != inside j && crosses h w i j)

/-- The length for a planar pairing of the given size and half size. -/
def planarLength (n h k : ℕ) : ℕ :=
  n*(n-1)/2 + if h = 0 then k else n-k

/-- The unmodified word must have two more letters than a planar target
with the same half size. -/
def candidate (h : ℕ) (w : List ℕ) : Bool :=
  unseparated h w &&
    let W := canonical h w
    W.first.length + W.second.length == planarLength w.length h W.size + 2

/-- All possible canonical input permutations after the two necessary tests. -/
def inputs (n h : ℕ) : List (List ℕ) :=
  (List.range n).permutations'.filter (candidate h)

/-- The order of names in the list and the ordered pairs seen at contacts. -/
structure State where
  names : List ℕ
  contacts : List (ℕ × ℕ)

/-- Read a segment of the word, starting at position `j`. An omission records
the two names in their current order and every other letter exchanges them. -/
def run (p : ℕ × ℕ) (j : ℕ) (s : State) : List ℕ → State
  | [] => s
  | k :: ks =>
    let x := s.names[k]?.getD 0
    let y := s.names[k+1]?.getD 0
    let next : State := if j == p.1 || j == p.2 then
        ⟨s.names, (x,y) :: s.contacts⟩
      else ⟨(s.names.set k y).set (k+1) x, s.contacts⟩
    run p (j+1) next ks

/-- The pairing and the comparisons after omitting the two letters `sites`. -/
structure Repair where
  sites : ℕ × ℕ
  pairing : List ℕ
  contacts : List (ℕ × ℕ)

/-- The local test before following the return. Check the halves, planarity
and the minimum length for the resulting pairing. -/
def repair (n h : ℕ) (W : Word) (p : ℕ × ℕ) : Option Repair :=
  let names := List.range n
  let mid := run p 0 ⟨names, []⟩ W.first
  let out := run p W.first.length mid W.second
  let z := names.map out.names.reverse.idxOf
  let left := mid.names.take W.size
  let Z := canonical h z
  if names.all (fun i => left.contains i == top h z i) && planar h z &&
      Z.first.length + Z.second.length + 2 == W.first.length + W.second.length then
    some ⟨p,z,out.contacts⟩
  else none

/-- The two omissions are specified by their increasing indices. -/
def pairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun j => (List.range j).map (·,j)

/-- All accepted pairs before imposing the return condition. -/
def options (n h : ℕ) (w : List ℕ) : List Repair :=
  let W := canonical h w
  (pairs (W.first.length + W.second.length)).filterMap (repair n h W)

/-- Successive X inputs in the orbit of the root under the pairing
followed by the exterior return. -/
def orbit (z r : List ℕ) (root : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => root :: orbit z r (r[z[root]?.getD 0]?.getD 0) k

/-- The orbit sees every input and visits the earlier name first at
each of the two contacts. -/
def wins (n : ℕ) (r : List ℕ) (root : ℕ) (o : Repair) : Bool :=
  let order := orbit o.pairing r root n
  (List.range n).all order.contains &&
    o.contacts.all fun (i,j) => decide (order.idxOf i < order.idxOf j)

/-- Every planar exterior return in the opposite colour order. -/
def returns (n h : ℕ) : List (List ℕ) :=
  (List.range n).permutations'.filter (planar (1-h))

/-- For one canonical word test all returns and cuts. No assumption on
the size, degrees or connectivity of the resulting link is needed. -/
def checkWord (n h : ℕ) (w : List ℕ) : Bool :=
  let opts := options n h w
  (returns n h).all fun r => (List.range n).all fun root =>
    decide ((opts.filter (wins n r root)).length ≤ 1)

/-- The length formula on planar permutations, used to discard impossible
input words before testing pairs of omissions. -/
def checkLengths (n h : ℕ) : Bool :=
  (List.range n).permutations'.all fun z =>
    !planar h z ||
      let Z := canonical h z
      Z.first.length + Z.second.length == planarLength n h Z.size


end SymFun.HookRibbon.Circular.Tours.LargeLink.Disk
