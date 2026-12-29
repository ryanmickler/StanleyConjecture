/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-!
# The triangular grid: heights, rhombi, darts and basic identities

Vertices of the triangular lattice are `ℤ × ℤ`, with six unit directions `u k` for `k : ZMod 6`.
A height function `h : Vtx → R` has a slack on every unit rhombus, and a hive is a height function
with nonnegative slacks on every rhombus lying in the triangle `Tri n`.

## Alignment with `AFPublic`

The core `TriGrid` definitions and basic identities in this file mirror
`AFPublic.Shared.Combinatorics.TriangularGrid.Defs` and
`AFPublic.Shared.Combinatorics.TriangularGrid.Basic` from
[PerAlexandersson/AFPublic](https://github.com/PerAlexandersson/AFPublic)
(Apache-2.0 license, commit `800f2b8c52c648518e0e57128f889b6c8516ffdf`), adapted to
Lean `v4.34.0-rc2` (omitting Lean 4.36 `module` / `public` / `@[expose]` syntax and using
`omega` / `linarith` in place of `lia`). When this repository later upgrades to Lean 4.36+ and adds
`AFPublic` as a Lake dependency, the mirrored declarations here can be replaced by direct imports of
`AFPublic.Shared.Combinatorics.TriangularGrid.{Defs,Basic}`.

Declarations marked as local extensions (`IsHiveOver`, `IsIntHive`, `triFinset`, the explicit
three-direction rhombus characterizations, and linearity/scaling lemmas for `IsHiveOver`) extend
`AFPublic`'s `TriGrid` interface for integer hive counting and polyhedral scaling.

## Main declarations

* `TriGrid.Vtx`, `TriGrid.u`, `TriGrid.slack`, `TriGrid.Tri`, `TriGrid.Inner`, `TriGrid.RhombIn`.
* `TriGrid.IsHive`, `TriGrid.Flat`, `TriGrid.IsHiveOver`, `TriGrid.IsIntHive`.
* `TriGrid.Dart`, `Dart.ccw`, `Dart.cw`, `TriGrid.Supp`, `Dart.negRhomb`, `TriGrid.edgeNorm`,
  `TriGrid.ClosedWalk`, `TriGrid.WalkData`, `TriGrid.State`.
* `TriGrid.slack_swap`, `TriGrid.slack_add_slack_hexagon`, `TriGrid.Flat.hexagon`,
  `TriGrid.isHiveOver_iff_three`, `TriGrid.triFinset`.
-/

namespace TriGrid

/-! ### Core definitions (mirrored from `AFPublic.Shared.Combinatorics.TriangularGrid.Defs`) -/

/-- Vertices of the triangular lattice.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.Vtx`, commit `800f2b8c`). -/
abbrev Vtx : Type := ℤ × ℤ

/-- The six unit directions; `u (k + 1)` is `u k` turned by 60°.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.u`, commit `800f2b8c`). -/
def u : ZMod 6 → Vtx := ![(0, 1), (1, 1), (1, 0), (0, -1), (-1, -1), (-1, 0)]

/-- Slack of the rhombus with short diagonal `p, p + u k`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.slack`, commit `800f2b8c`). -/
def slack {R : Type*} [AddCommGroup R] (h : Vtx → R) (p : Vtx) (k : ZMod 6) : R :=
  h p + h (p + u k) - h (p + u (k + 1)) - h (p + u (k - 1))

/-- The hive triangle of size `n`: vertices `(j, i)` with `0 ≤ j ≤ i ≤ n`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.Tri`, commit `800f2b8c`). -/
def Tri (n : ℕ) : Set Vtx := {v | 0 ≤ v.1 ∧ v.1 ≤ v.2 ∧ v.2 ≤ (n : ℤ)}

/-- The interior of the hive triangle of size `n`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.Inner`, commit `800f2b8c`). -/
def Inner (n : ℕ) : Set Vtx := {v | 0 < v.1 ∧ v.1 < v.2 ∧ v.2 < (n : ℤ)}

/-- The rhombus with short diagonal `p, p + u k` lies in `Tri n`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.RhombIn`, commit `800f2b8c`). -/
def RhombIn (n : ℕ) (p : Vtx) (k : ZMod 6) : Prop :=
  p ∈ Tri n ∧ p + u k ∈ Tri n ∧ p + u (k + 1) ∈ Tri n ∧ p + u (k - 1) ∈ Tri n

/-- A rational hive: nonnegative slack on every rhombus of `Tri n`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.IsHive`, commit `800f2b8c`). -/
def IsHive (n : ℕ) (f : Vtx → ℚ) : Prop := ∀ p k, RhombIn n p k → 0 ≤ slack f p k

/-- A flat rhombus of `f` in `Tri n`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.Flat`, commit `800f2b8c`). -/
def Flat (n : ℕ) (f : Vtx → ℚ) (p : Vtx) (k : ZMod 6) : Prop :=
  RhombIn n p k ∧ slack f p k = 0

/-- Directed crossing of the edge `p, p + u k`, with `p` on the left.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.Dart`, commit `800f2b8c`). -/
structure Dart where
  /-- The left endpoint. -/
  p : Vtx
  /-- The direction of the crossed edge. -/
  k : ZMod 6
deriving DecidableEq

/-- Counterclockwise turn: pivot on the left endpoint.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.Dart.ccw`, commit `800f2b8c`). -/
def Dart.ccw (D : Dart) : Dart := ⟨D.p, D.k + 1⟩

/-- Clockwise turn: pivot on the right endpoint.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.Dart.cw`, commit `800f2b8c`). -/
def Dart.cw (D : Dart) : Dart := ⟨D.p + u (D.k + 1), D.k - 1⟩

/-- The dart crosses an edge on which `d` decreases from left to right.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.Supp`, commit `800f2b8c`). -/
def Supp (d : Vtx → ℤ) (D : Dart) : Prop := d (D.p + u D.k) < d D.p

/-- The rhombus in which a ccw turn at `D`, or two cw turns at `D`, is negative.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.Dart.negRhomb`, commit `800f2b8c`). -/
def Dart.negRhomb (D : Dart) : Vtx × ZMod 6 := (D.p + u D.k, D.k + 2)

/-- `ℓ¹` norm of the edge differences, each edge once (`0` for infinite support).
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.edgeNorm`, commit `800f2b8c`). -/
noncomputable def edgeNorm (d : Vtx → ℤ) : ℤ :=
  ∑ᶠ p : Vtx, ∑ k : Fin 3, |d (p + u (k : ℕ)) - d p|

/-- A cyclic list of darts, each obtained from the previous one by a turn.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.ClosedWalk`, commit `800f2b8c`). -/
structure ClosedWalk where
  /-- The darts in order. -/
  darts : List Dart
  /-- The walk is nonempty. -/
  ne_nil : darts ≠ []
  /-- Each consecutive dart is a clockwise or counterclockwise turn from the previous one. -/
  chain : ∀ i : Fin darts.length,
    darts[(i.1 + 1) % darts.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil ne_nil)) =
        (darts[i]).ccw ∨
      darts[(i.1 + 1) % darts.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil ne_nil)) =
        (darts[i]).cw

/-- Data of a triangular-grid walk: a hive and a zero-boundary integer variation that is flat on
the hive's flat rhombi.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.WalkData`, commit `800f2b8c`). -/
structure WalkData (n : ℕ) where
  /-- The hive. -/
  f : Vtx → ℚ
  /-- Hive condition for `f`. -/
  hf : IsHive n f
  /-- The integer variation. -/
  d : Vtx → ℤ
  /-- Vanishing outside the interior of `Tri n`. -/
  hd : ∀ v, v ∉ Inner n → d v = 0
  /-- Preservation of flat rhombi of `f`. -/
  hflat : ∀ p k, Flat n f p k → slack d p k = 0

/-- A state of the walk: the last dart, whether the last turn was clockwise, and whether it
opened a swerve.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.State`, commit `800f2b8c`). -/
structure State where
  /-- The final dart of the last turn. -/
  D : Dart
  /-- The last turn was clockwise. -/
  cw : Bool
  /-- The last turn opened a swerve. -/
  mid : Bool
deriving DecidableEq

/-- Exhaustion of the six directions in `ZMod 6`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Defs` (`TriGrid.direction_cases`, commit `800f2b8c`). -/
theorem direction_cases : ∀ k : ZMod 6,
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide

/-! ### Basic identities (mirrored from `AFPublic.Shared.Combinatorics.TriangularGrid.Basic`) -/

/-- Offsets in `ZMod 6` normalize `- 1` to `+ 5`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.sub_one_eq`, commit `800f2b8c`). -/
theorem sub_one_eq (k : ZMod 6) : k - 1 = k + 5 := by
  fin_cases k <;> decide

/-- Triangle relation `u k + u (k + 2) = u (k + 1)` among unit directions.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.u_add`, commit `800f2b8c`). -/
theorem u_add (k : ZMod 6) : u k + u (k + 2) = u (k + 1) := by
  fin_cases k <;> decide

/-- Opposite unit directions satisfy `u (k + 3) = -u k`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.u_neg`, commit `800f2b8c`). -/
theorem u_neg (k : ZMod 6) : u (k + 3) = -u k := by
  fin_cases k <;> decide

/-- Triangle relation `u k + u (k + 4) = u (k + 5)` among unit directions.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.u_add_u_add_four`, commit `800f2b8c`). -/
theorem u_add_u_add_four (k : ZMod 6) : u k + u (k + 4) = u (k + 5) := by
  fin_cases k <;> decide

/-- Both coordinates of every unit direction lie in `{-1, 0, 1}`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.u_bounds`, commit `800f2b8c`). -/
theorem u_bounds (j : ZMod 6) : -1 ≤ (u j).1 ∧ (u j).1 ≤ 1 ∧ -1 ≤ (u j).2 ∧ (u j).2 ≤ 1 := by
  fin_cases j <;> decide

/-- Stepping along `u k` and then along the opposite direction `u (k + 3)` returns to `p`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.add_u_add_u_three`, commit `800f2b8c`). -/
theorem add_u_add_u_three (p : Vtx) (k : ZMod 6) : p + u k + u (k + 3) = p := by
  rw [u_neg]; abel

/-- Vertex form of `u_add_u_add_four`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.add_u_add_u_four`, commit `800f2b8c`). -/
theorem add_u_add_u_four (p : Vtx) (k : ZMod 6) : p + u k + u (k + 4) = p + u (k + 5) := by
  rw [add_assoc, u_add_u_add_four]

/-- Vertex form of `u_add`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.add_u_add_u_two`, commit `800f2b8c`). -/
theorem add_u_add_u_two (p : Vtx) (k : ZMod 6) : p + u k + u (k + 2) = p + u (k + 1) := by
  rw [add_assoc, u_add]

/-- Reversing the short diagonal of a rhombus preserves its slack.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.slack_swap`, commit `800f2b8c`). -/
theorem slack_swap {R : Type*} [AddCommGroup R] (h : Vtx → R) (p : Vtx) (k : ZMod 6) :
    slack h (p + u k) (k + 3) = slack h p k := by
  simp only [slack]
  rw [show k + 3 + 1 = k + 4 by ring, show k + 3 - 1 = k + 2 by ring,
    add_u_add_u_three, add_u_add_u_four, add_u_add_u_two, sub_one_eq]
  abel

/-- Hexagon slack identity: the sum of two adjacent rhombus slacks at `p` equals the sum of the
two opposite rhombus slacks at `p`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.slack_add_slack_hexagon`, commit `800f2b8c`). -/
theorem slack_add_slack_hexagon {R : Type*} [AddCommGroup R] (h : Vtx → R) (p : Vtx)
    (k : ZMod 6) :
    slack h p k + slack h p (k + 1) = slack h p (k + 3) + slack h p (k + 4) := by
  unfold slack
  rw [show k + 1 + 1 = k + 2 by ring, show k + 1 - 1 = k by ring,
    show k + 3 + 1 = k + 4 by ring, show k + 3 - 1 = k + 2 by ring,
    show k + 4 + 1 = k + 5 by ring, show k + 4 - 1 = k + 3 by ring, sub_one_eq k]
  abel

/-- Reversing the short diagonal preserves membership of a rhombus in `Tri n`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.RhombIn.swap`, commit `800f2b8c`). -/
theorem RhombIn.swap {n : ℕ} {p : Vtx} {k : ZMod 6} (h : RhombIn n p k) :
    RhombIn n (p + u k) (k + 3) := by
  obtain ⟨a, b, c, d⟩ := h
  rw [sub_one_eq] at d
  unfold RhombIn
  rw [show k + 3 + 1 = k + 4 by ring, show k + 3 - 1 = k + 2 by ring,
    add_u_add_u_three, add_u_add_u_four, add_u_add_u_two]
  exact ⟨b, a, d, c⟩

/-- Reversing the short diagonal preserves flatness of a rhombus.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.Flat.swap`, commit `800f2b8c`). -/
theorem Flat.swap {n : ℕ} {f : Vtx → ℚ} {p : Vtx} {k : ZMod 6} (h : Flat n f p k) :
    Flat n f (p + u k) (k + 3) :=
  ⟨h.1.swap, by rw [slack_swap]; exact h.2⟩

/-- A clockwise turn followed by a counterclockwise turn translates the dart along `u (D.k + 1)`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.Dart.cw_ccw`, commit `800f2b8c`). -/
theorem Dart.cw_ccw (D : Dart) : D.cw.ccw = ⟨D.p + u (D.k + 1), D.k⟩ := by
  simp [Dart.cw, Dart.ccw]

/-- Slack is additive under subtraction of height functions.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.slack_sub`, commit `800f2b8c`). -/
theorem slack_sub {R : Type*} [AddCommGroup R] (g h : Vtx → R) (p : Vtx) (k : ZMod 6) :
    slack (fun v => g v - h v) p k = slack g p k - slack h p k := by
  simp only [slack]; abel

/-- Slack commutes with casting integer height functions to `ℚ`.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.slack_intCast`, commit `800f2b8c`). -/
theorem slack_intCast (d : Vtx → ℤ) (p : Vtx) (k : ZMod 6) :
    slack (fun v => (d v : ℚ)) p k = ((slack d p k : ℤ) : ℚ) := by
  simp [slack]

/-- Two adjacent flat rhombi of a hive at `p` force the two opposite rhombi at `p` to be flat.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.Flat.hexagon`, commit `800f2b8c`). -/
theorem Flat.hexagon {n : ℕ} {f : Vtx → ℚ} (hf : IsHive n f) {p : Vtx} {k : ZMod 6}
    (h₁ : Flat n f p k) (h₂ : Flat n f p (k + 1))
    (hin₁ : RhombIn n p (k + 3)) (hin₂ : RhombIn n p (k + 4)) :
    Flat n f p (k + 3) ∧ Flat n f p (k + 4) := by
  have e := slack_add_slack_hexagon f p k
  rw [h₁.2, h₂.2, zero_add] at e
  have a := hf p _ hin₁
  have b := hf p _ hin₂
  exact ⟨⟨hin₁, by linarith⟩, ⟨hin₂, by linarith⟩⟩

private lemma finite_supp_edge (n : ℕ) (d : Vtx → ℤ) (hd : ∀ v, v ∉ Inner n → d v = 0) :
    (Function.support fun p : Vtx => ∑ k : Fin 3, |d (p + u (k : ℕ)) - d p|).Finite := by
  refine (Set.finite_Icc ((-1 : ℤ), (-1 : ℤ)) ((n : ℤ), (n : ℤ))).subset ?_
  intro p hp
  simp only [Function.mem_support] at hp
  by_contra hnot
  refine hp (Finset.sum_eq_zero fun k _ => ?_)
  have h0 : d p = 0 := by
    apply hd; intro hi; apply hnot
    simp only [Inner, Set.mem_ofPred_eq] at hi
    simp only [Set.mem_Icc, Prod.le_def]
    omega
  have h1 : d (p + u (k : ℕ)) = 0 := by
    apply hd; intro hi; apply hnot
    simp only [Inner, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hi
    have hb := u_bounds ((k : ℕ) : ZMod 6)
    simp only [Set.mem_Icc, Prod.le_def]
    omega
  rw [h0, h1]; simp

/-- The edge norm is always nonnegative.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.edgeNorm_nonneg`, commit `800f2b8c`). -/
theorem edgeNorm_nonneg (d : Vtx → ℤ) : 0 ≤ edgeNorm d :=
  finsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- A zero-boundary integer variation has zero edge norm iff it vanishes identically.
Mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.Basic` (`TriGrid.edgeNorm_eq_zero_iff`, commit `800f2b8c`). -/
theorem edgeNorm_eq_zero_iff {n : ℕ} (d : Vtx → ℤ) (hd : ∀ v, v ∉ Inner n → d v = 0) :
    edgeNorm d = 0 ↔ d = 0 := by
  constructor
  · intro h
    by_contra hne
    have hex : ∃ (p : Vtx) (k : Fin 3), d (p + u (k : ℕ)) ≠ d p := by
      by_contra hall
      push Not at hall
      apply hne
      have hx : ∀ a b : ℤ, d (a + 1, b) = d (a, b) := fun a b => by
        simpa [u] using hall (a, b) 2
      have hy : ∀ a b : ℤ, d (a, b + 1) = d (a, b) := fun a b => by
        simpa [u] using hall (a, b) 0
      have hx' : ∀ a b : ℤ, d (a, b) = d (0, b) := fun a b => by
        induction a using Int.induction_on with
        | zero => rfl
        | succ i ih => rw [hx, ih]
        | pred i ih => rw [← ih, ← hx]; simp
      have hy' : ∀ b : ℤ, d (0, b) = d (0, 0) := fun b => by
        induction b using Int.induction_on with
        | zero => rfl
        | succ i ih => rw [hy, ih]
        | pred i ih => rw [← ih, ← hy]; simp
      have h00 : d (0, 0) = 0 := hd _ (by simp [Inner])
      funext v
      rw [hx', hy', h00]; rfl
    obtain ⟨p, k, hk⟩ := hex
    have hpos : 0 < edgeNorm d := by
      unfold edgeNorm
      refine finsum_pos (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
        (finite_supp_edge n d hd)
      refine ⟨p, ?_⟩
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k : Fin 3 =>
        |d (p + u (k : ℕ)) - d p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
      exact abs_pos.2 (sub_ne_zero.2 hk)
    omega
  · rintro rfl
    simp [edgeNorm]

/-! ### Local extensions for integer/general hives and finite triangle enumeration -/

/-- Polymorphic hive predicate over an ordered additive group `R` (`ℤ`, `ℚ`, `ℝ`).
Local extension of `TriGrid.IsHive`. -/
def IsHiveOver {R : Type*} [AddCommGroup R] [PartialOrder R] (n : ℕ) (h : Vtx → R) : Prop :=
  ∀ p k, RhombIn n p k → 0 ≤ slack h p k

/-- An integer hive on `Tri n`. Local extension of `TriGrid.IsHive`. -/
abbrev IsIntHive (n : ℕ) (h : Vtx → ℤ) : Prop := IsHiveOver n h

/-- `IsHive` is definitionally `IsHiveOver` specialized to `ℚ`. -/
theorem isHive_iff_isHiveOver {n : ℕ} {f : Vtx → ℚ} : IsHive n f ↔ IsHiveOver n f := Iff.rfl

/-- An integer height function is an integer hive iff its cast to `ℚ` is a rational hive. -/
theorem isHive_intCast_iff {n : ℕ} {h : Vtx → ℤ} :
    IsHive n (fun v => (h v : ℚ)) ↔ IsIntHive n h := by
  constructor <;> intro hh p k hr <;> have := hh p k hr <;> rw [slack_intCast] at * <;>
    exact_mod_cast this

/-- Slack is additive under pointwise addition of height functions. -/
theorem slack_add {R : Type*} [AddCommGroup R] (g h : Vtx → R) (p : Vtx) (k : ZMod 6) :
    slack (g + h) p k = slack g p k + slack h p k := by
  simp only [slack, Pi.add_apply]; abel

/-- Slack commutes with natural-number scalar multiplication. -/
theorem slack_nsmul {R : Type*} [AddCommGroup R] (c : ℕ) (h : Vtx → R) (p : Vtx) (k : ZMod 6) :
    slack (c • h) p k = c • slack h p k := by
  simp only [slack, Pi.smul_apply, smul_add, smul_sub]

/-- Slack commutes with scalar multiplication over a ring. -/
theorem slack_smul {R : Type*} [CommRing R] (c : R) (h : Vtx → R) (p : Vtx) (k : ZMod 6) :
    slack (c • h) p k = c * slack h p k := by
  simp only [slack, Pi.smul_apply, smul_eq_mul]; ring

/-- Pointwise sum of two hives over an ordered additive group is a hive. -/
theorem isHiveOver_add {R : Type*} [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    {n : ℕ} {g h : Vtx → R} (hg : IsHiveOver n g) (hh : IsHiveOver n h) :
    IsHiveOver n (g + h) := fun p k hr => by
  rw [slack_add]; exact add_nonneg (hg p k hr) (hh p k hr)

/-- Natural-number multiple of a hive over an ordered additive group is a hive. -/
theorem isHiveOver_nsmul {R : Type*} [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    {n : ℕ} {h : Vtx → R} (hh : IsHiveOver n h) (c : ℕ) :
    IsHiveOver n (c • h) := fun p k hr => by
  rw [slack_nsmul]; exact nsmul_nonneg (hh p k hr) c

/-- Nonnegative rational scaling preserves rational hives. -/
theorem isHive_smul {n : ℕ} {f : Vtx → ℚ} (hf : IsHive n f) {c : ℚ} (hc : 0 ≤ c) :
    IsHive n (c • f) := fun p k hr => by
  rw [slack_smul]; exact mul_nonneg hc (hf p k hr)

/-- Evaluation of `u 0`. -/
theorem u_zero : u 0 = (0, 1) := by decide
/-- Evaluation of `u 1`. -/
theorem u_one : u 1 = (1, 1) := by decide
/-- Evaluation of `u 2`. -/
theorem u_two : u 2 = (1, 0) := by decide
/-- Evaluation of `u 3`. -/
theorem u_three : u 3 = (0, -1) := by decide
/-- Evaluation of `u 4`. -/
theorem u_four : u 4 = (-1, -1) := by decide
/-- Evaluation of `u 5`. -/
theorem u_five : u 5 = (-1, 0) := by decide

/-- Explicit coordinate characterization of `RhombIn n (j, i) 0`. -/
theorem rhombIn_zero_iff {n : ℕ} {j i : ℤ} :
    RhombIn n (j, i) 0 ↔ 1 ≤ j ∧ j ≤ i ∧ i + 1 ≤ (n : ℤ) := by
  simp only [RhombIn, Tri, Set.mem_ofPred_eq,
    show (0 : ZMod 6) + 1 = 1 by decide, show (0 : ZMod 6) - 1 = 5 by decide,
    u_zero, u_one, u_five, Prod.add_def]
  omega

/-- Explicit coordinate characterization of `RhombIn n (j, i) 1`. -/
theorem rhombIn_one_iff {n : ℕ} {j i : ℤ} :
    RhombIn n (j, i) 1 ↔ 0 ≤ j ∧ j + 1 ≤ i ∧ i + 1 ≤ (n : ℤ) := by
  simp only [RhombIn, Tri, Set.mem_ofPred_eq,
    show (1 : ZMod 6) + 1 = 2 by decide, show (1 : ZMod 6) - 1 = 0 by decide,
    u_zero, u_one, u_two, Prod.add_def]
  omega

/-- Explicit coordinate characterization of `RhombIn n (j, i) 2`. -/
theorem rhombIn_two_iff {n : ℕ} {j i : ℤ} :
    RhombIn n (j, i) 2 ↔ 0 ≤ j ∧ j + 1 ≤ i ∧ i + 1 ≤ (n : ℤ) := by
  simp only [RhombIn, Tri, Set.mem_ofPred_eq,
    show (2 : ZMod 6) + 1 = 3 by decide, show (2 : ZMod 6) - 1 = 1 by decide,
    u_one, u_two, u_three, Prod.add_def]
  omega

/-- Because `slack_swap` identifies directions `k` and `k + 3`, the hive condition on all six
directions in `ZMod 6` is equivalent to nonnegativity in the three canonical directions `0, 1, 2`. -/
theorem isHiveOver_iff_three {R : Type*} [AddCommGroup R] [PartialOrder R] {n : ℕ} {h : Vtx → R} :
    IsHiveOver n h ↔
      (∀ p, RhombIn n p 0 → 0 ≤ slack h p 0) ∧
      (∀ p, RhombIn n p 1 → 0 ≤ slack h p 1) ∧
      (∀ p, RhombIn n p 2 → 0 ≤ slack h p 2) := by
  constructor
  · intro hh
    exact ⟨fun p hr => hh p 0 hr, fun p hr => hh p 1 hr, fun p hr => hh p 2 hr⟩
  · rintro ⟨h0, h1, h2⟩ p k hr
    rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0 p hr
    · exact h1 p hr
    · exact h2 p hr
    · have hr' : RhombIn n (p + u 3) 0 := by
        simpa [show (3 : ZMod 6) + 3 = 0 by decide] using hr.swap
      rw [← slack_swap h p 3]
      simpa [show (3 : ZMod 6) + 3 = 0 by decide] using h0 (p + u 3) hr'
    · have hr' : RhombIn n (p + u 4) 1 := by
        simpa [show (4 : ZMod 6) + 3 = 1 by decide] using hr.swap
      rw [← slack_swap h p 4]
      simpa [show (4 : ZMod 6) + 3 = 1 by decide] using h1 (p + u 4) hr'
    · have hr' : RhombIn n (p + u 5) 2 := by
        simpa [show (5 : ZMod 6) + 3 = 2 by decide] using hr.swap
      rw [← slack_swap h p 5]
      simpa [show (5 : ZMod 6) + 3 = 2 by decide] using h2 (p + u 5) hr'

/-- Explicit formula for `slack h (j, i) 0`. -/
theorem slack_zero_apply {R : Type*} [AddCommGroup R] (h : Vtx → R) (j i : ℤ) :
    slack h (j, i) 0 = h (j, i) + h (j, i + 1) - h (j + 1, i + 1) - h (j - 1, i) := by
  simp only [slack, show (0 : ZMod 6) + 1 = 1 by decide, show (0 : ZMod 6) - 1 = 5 by decide,
    u_zero, u_one, u_five, Prod.add_def, add_zero, sub_eq_add_neg]

/-- Explicit formula for `slack h (j, i) 1`. -/
theorem slack_one_apply {R : Type*} [AddCommGroup R] (h : Vtx → R) (j i : ℤ) :
    slack h (j, i) 1 = h (j, i) + h (j + 1, i + 1) - h (j + 1, i) - h (j, i + 1) := by
  simp only [slack, show (1 : ZMod 6) + 1 = 2 by decide, show (1 : ZMod 6) - 1 = 0 by decide,
    u_zero, u_one, u_two, Prod.add_def, add_zero]

/-- Explicit formula for `slack h (j, i) 2`. -/
theorem slack_two_apply {R : Type*} [AddCommGroup R] (h : Vtx → R) (j i : ℤ) :
    slack h (j, i) 2 = h (j, i) + h (j + 1, i) - h (j, i - 1) - h (j + 1, i + 1) := by
  simp only [slack, show (2 : ZMod 6) + 1 = 3 by decide, show (2 : ZMod 6) - 1 = 1 by decide,
    u_one, u_two, u_three, Prod.add_def, add_zero, sub_eq_add_neg]

/-- Finite set of all lattice vertices in `Tri n`. -/
def triFinset (n : ℕ) : Finset Vtx :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 ≤ p.2)).image
    (fun p => ((p.1 : ℤ), (p.2 : ℤ)))

/-- Membership in `triFinset n` is equivalent to membership in `Tri n`. -/
theorem mem_triFinset {n : ℕ} {v : Vtx} : v ∈ triFinset n ↔ v ∈ Tri n := by
  rcases v with ⟨j, i⟩
  simp only [triFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Prod.mk.injEq, Tri, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl, rfl⟩
    omega
  · rintro ⟨hj, hji, hin⟩
    refine ⟨(j.toNat, i.toNat), ⟨⟨by omega, by omega⟩, by omega⟩, ?_, ?_⟩ <;> omega

/-- Decidable membership in `Tri n`. -/
instance instDecidableMemTri (n : ℕ) (v : Vtx) : Decidable (v ∈ Tri n) :=
  inferInstanceAs (Decidable (0 ≤ v.1 ∧ v.1 ≤ v.2 ∧ v.2 ≤ (n : ℤ)))

end TriGrid
