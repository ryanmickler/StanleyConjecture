import StanleyConj.HookRibbonToursPlanar

/-!
# Two repairs on four or six endpoints

We use the two noncrossing pairings directly for the changed-label
case of Theorem 2 of GPT Astra 6.3, *Integral mixed differences for
every hook by a shelling of the circular complex*, unpublished
`mixed_hook_tours.md` at `6a9e64d`, §3. This test uses only the positions on
the extended line that take part in one of the two transpositions.
-/

namespace SymFun.HookRibbon.Circular.Tours

/-- With two X and two Y positions distinct, a switch preserving
noncrossing changes the number of X inputs preceding their Y partners.
Thus preserving or exchanging the two block choices is impossible. -/
theorem four_endpoints {x y u v : ℕ}
    (xy : x ≠ y) (uv : u ≠ v) (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v)
    (f : uncrossed x v y u) (g : uncrossed x u y v)
    (blocks : ((x < v ↔ x < u) ∧ (y < u ↔ y < v)) ∨
      ((x < v ↔ y < v) ∧ (y < u ↔ x < u))) : False := by
  unfold uncrossed insideArc at *
  grind

/-- Two paths at a crossing have ordered X inputs if the crossing
is in the first grid, and ordered Y inputs if in the second grid.
The order of their blocks at the join is determined when they differ. -/
def crossingOrder (first lead : Prop) (x y u v : ℕ) :=
  (first → ((x < y ↔ lead) ∧ (lead → y < v → x < u) ∧ (¬ lead → x < u → y < v))) ∧
  (¬ first → ((u < v ↔ lead) ∧ (lead → x < u → y < v) ∧ (¬ lead → y < v → x < u)))

set_option maxHeartbeats 1800000 in
/-- Three paths cannot participate in two distinct switches with
their common input on the same side at both. The first repair pairs
`x,y,z` with `v,u,w` and the other with `w,v,u`. The three block
assignments on the ridge change places only for a switch in the first
grid. The order hypotheses use the actual crossings in the two repairs. -/
theorem six_endpoints {x y z u v w : ℕ} {first second lead : Prop}
    [Decidable first] [Decidable second]
    (hord : second → first)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (xu : x ≠ u) (yu : y ≠ u) (yv : y ≠ v) (yw : y ≠ w)
    (zu : z ≠ u) (zv : z ≠ v) (zw : z ≠ w)
    (f₁ : uncrossed x v y u) (f₂ : uncrossed x v z w) (f₃ : uncrossed y u z w)
    (g₁ : uncrossed x w y v) (g₂ : uncrossed x w z u) (g₃ : uncrossed y v z u)
    (h₁ : crossingOrder first lead x y w v)
    (h₂ : crossingOrder second lead y z u w)
    (b₁ : (if first then y < u else x < v) ↔ (if second then z < u else x < w))
    (b₂ : (if first then x < v else y < u) ↔ y < v)
    (b₃ : z < w ↔ (if second then x < w else z < u)) : False := by
  unfold uncrossed insideArc crossingOrder at *
  grind (splits := 36)

end SymFun.HookRibbon.Circular.Tours
