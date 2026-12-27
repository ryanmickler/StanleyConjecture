import StanleyConj.HookRibbonToursInterior

/-!
# The three one-line repairs of a ridge

We separate the construction on a single line from compatibility with
the opposite line. The triangle in `residual_tour.md` at `3424741`,
§3, Lemma 3, gives three possible transpositions of the same three
inputs. Each restores a largest support on the changed line.
The same condition applies to the ordinary complex in
`mixed_hook_tours.md` at `6a9e64d`, §§3–4.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p : ℕ}

/-- Omitting a crossing of the ridge word at `y` restores a largest
support of ranks `u,v` on side `s` and switches the inputs `i,j`.
No condition is imposed on the resulting pair of labels. -/
def AvailableSwitch (u v : ℕ) (R : Finset (Site p)) (s : Bool) (i j : ℕ) : Prop :=
  ∃ y : Site p, side y = s ∧ y ∉ R ∧
    lineSupport (insert y R) s ∈ supports p u v ∧ changeAt R y = swap i j

/-- Deleting `x` leaves a word with two further one-line repairs.
Together with the original switch, they realize the three pairs
of distinct inputs `i,j,k` of one line. -/
def TriangleRepairs (u v : ℕ) (F : Finset (Site p)) (x : Site p) : Prop :=
  ∃ i j k : ℕ, i < 2*p ∧ j < 2*p ∧ k < 2*p ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    changeAt (F.erase x) x = swap i j ∧
    AvailableSwitch u v (F.erase x) (side x) i k ∧
    AvailableSwitch u v (F.erase x) (side x) j k

/-- The one-line part of the nonfixed contact argument. For a
contact between nonfixed paths, one can repair the deletion either
without changing the label or by a triangle of switches. -/
def NonfixedRepairs (p a b : ℕ) : Prop :=
  ∀ F ∈ pairedFacets p a b, ∀ x ∈ F, NonfixedContact a b F x →
    LineRepair (if side x then b else a) (if side x then a else b) F x ∨
    TriangleRepairs (if side x then b else a) (if side x then a else b) F x

end SymFun.HookRibbon.Circular.Tours
