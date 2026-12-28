import StanleyConj.HiveLR

/-!
# Knutson–Tao–Woodward puzzles on `TriGrid` and the puzzle-to-Horn slack identity

This module defines Knutson–Tao–Woodward (KTW) puzzles on the `TriGrid` triangular lattice of
`StanleyConj/TriGridDefs.lean`, establishes the exact telescoping identity expressing a Horn
boundary defect as the sum of hive slacks over the `(0, 1)`-rhombi of a puzzle, and introduces
the convex-hive involution used by the KTW puzzle–hive bijection in
`StanleyConj/HivePuzzleBijection.lean`.

## Alignment with `AFPublic`

All lattice geometry (`Vtx`, `u`, `Tri`, `RhombIn`, `slack`, `IsHiveOver`, `Flat`) is inherited
directly from `StanleyConj/TriGridDefs.lean`, which mirrors
`AFPublic.Shared.Combinatorics.TriangularGrid.{Defs,Basic}`
([PerAlexandersson/AFPublic](https://github.com/PerAlexandersson/AFPublic), commit
`800f2b8c52c648518e0e57128f889b6c8516ffdf`, Apache-2.0). Following the zero-extension style of
`SkewGT.hiveHeight` in `AFPublic`'s `HiveChart.lean`, puzzle edge labels default to `.zero` off
the edges of `Tri n` so that `Puzzle n I J K` embeds cleanly into a finite function type.

## Conventions

An edge of `Tri n` has one of three canonical directions indexed by `d : Fin 3`, corresponding to
`u (d : ZMod 6)`:
* `d = 0`: vertical edge `p → p + (0, 1)` (`u 0`),
* `d = 1`: diagonal edge `p → p + (1, 1)` (`u 1`),
* `d = 2`: horizontal edge `p → p + (1, 0)` (`u 2`).

For a hive `h` with `HasBoundary n lam mu nu h`:
* Left boundary edges `(0, p) → (0, p + 1)` have hive increment `nu p` and puzzle boundary `J`,
* Bottom boundary edges `(q, n) → (q + 1, n)` have hive increment `mu q` and puzzle boundary `I`,
* Diagonal boundary edges `(r, r) → (r + 1, r + 1)` have hive increment `lam r` and puzzle
  boundary `K`.

With this orientation, an interior `10`-edge `(p, d)` of a puzzle `P` is the shared internal edge
of the unit rhombus `RhombIn n p (d : ZMod 6)` with **no** coordinate shift, and every
`(0, 1)`-rhombus of `P` contributes `+slack h p (d : ZMod 6)` to
`∑_{q ∈ I} mu q + ∑_{p ∈ J} nu p - ∑_{r ∈ K} lam r`.

## Main declarations

* `Hive.PuzzleLabel`, `Hive.ValidUp`, `Hive.ValidDown`, `Hive.Puzzle`.
* `Hive.Puzzle.rhombIn_of_ten`: every `.ten`-edge of a puzzle defines a valid `RhombIn n p d`.
* `Hive.puzzle_horn_slack_eq`: exact telescoping identity expressing
  `∑_{q ∈ I} mu q + ∑_{p ∈ J} nu p - ∑_{r ∈ K} lam r` as the sum of `slack h p d` over all
  `.ten`-edges of `P`.
* `Hive.horn_inequality_of_puzzle`: nonnegativity of the Horn defect for any hive.
* `Hive.flat_of_puzzle_tight`: tightness of a Horn inequality forces every `.ten`-rhombus of `P`
  to be flat in `h`.
* `Hive.hornPart` and its order-embedding row-length formula `Hive.hornPart_rowLen_rev`.
* `Hive.ConvexHive` and `Hive.intHiveEquivConvexHive`.

## References

* A. Knutson, T. Tao, and C. Woodward, *The honeycomb model of `GL_n(ℂ)` tensor products II:
  Puzzles determine facets of the Littlewood–Richardson cone*, J. Amer. Math. Soc. 17 (2004),
  19–48, `arXiv:math/0107011v2`.
* W. Fulton, *Eigenvalues, invariant factors, highest weights, and Schubert calculus*, Bull. Amer.
  Math. Soc. 37 (2000), 209–249, `arXiv:math/9908012v3`.
* R. C. King, C. Tollu, and F. Toumazet, *Factorisation of Littlewood–Richardson coefficients*,
  J. Combin. Theory Ser. A 116 (2009), 314–333.
-/

noncomputable section

open Finset TriGrid

namespace Hive

/-! ### Puzzle labels, triangle rules, and edge-labeled puzzles on `TriGrid` -/

/-- Edge labels of a Knutson–Tao–Woodward puzzle (`0`, `1`, and `10`). -/
inductive PuzzleLabel : Type
  | zero
  | one
  | ten
  deriving DecidableEq, Repr

/-- `Fintype` instance for the three puzzle edge labels. -/
instance : Fintype PuzzleLabel where
  elems := {.zero, .one, .ten}
  complete x := by cases x <;> simp

/-- Canonical `ZMod 6` direction attached to `d : Fin 3`. -/
def dirZMod (d : Fin 3) : ZMod 6 :=
  match d with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2

/-- Predicate that the oriented edge `(p, d)` lies in `Tri n`. -/
def EdgeIn (n : ℕ) (p : Vtx) (d : Fin 3) : Prop :=
  p ∈ Tri n ∧ p + u (dirZMod d) ∈ Tri n

/-- Decidability of `EdgeIn n p d`. -/
instance instDecidableEdgeIn (n : ℕ) (p : Vtx) (d : Fin 3) : Decidable (EdgeIn n p d) :=
  inferInstanceAs (Decidable (p ∈ Tri n ∧ p + u (dirZMod d) ∈ Tri n))

/-- Explicit coordinate characterization of vertical edges (`d = 0`) in `Tri n`. -/
theorem edgeIn_zero_iff {n : ℕ} {j i : ℤ} :
    EdgeIn n (j, i) 0 ↔ 0 ≤ j ∧ j ≤ i ∧ i + 1 ≤ (n : ℤ) := by
  simp only [EdgeIn, dirZMod, Tri, Set.mem_ofPred_eq, u_zero, Prod.add_def, add_zero]
  omega

/-- Explicit coordinate characterization of diagonal edges (`d = 1`) in `Tri n`. -/
theorem edgeIn_one_iff {n : ℕ} {j i : ℤ} :
    EdgeIn n (j, i) 1 ↔ 0 ≤ j ∧ j ≤ i ∧ i + 1 ≤ (n : ℤ) := by
  simp only [EdgeIn, dirZMod, Tri, Set.mem_ofPred_eq, u_one, Prod.add_def]
  omega

/-- Explicit coordinate characterization of horizontal edges (`d = 2`) in `Tri n`. -/
theorem edgeIn_two_iff {n : ℕ} {j i : ℤ} :
    EdgeIn n (j, i) 2 ↔ 0 ≤ j ∧ j + 1 ≤ i ∧ i ≤ (n : ℤ) := by
  simp only [EdgeIn, dirZMod, Tri, Set.mem_ofPred_eq, u_two, Prod.add_def, add_zero]
  omega

/-- Valid edge-label triple `(eL, eB, eD)` on an upward unit triangle `Δ(j, i)`
with vertices `(j, i)`, `(j, i + 1)`, `(j + 1, i + 1)`:
either all `0`, all `1`, or a counterclockwise cyclic shift of `(0, 1, 10)`. -/
def ValidUp (eL eB eD : PuzzleLabel) : Prop :=
  (eL = .zero ∧ eB = .zero ∧ eD = .zero) ∨
  (eL = .one  ∧ eB = .one  ∧ eD = .one)  ∨
  (eL = .zero ∧ eB = .one  ∧ eD = .ten)  ∨
  (eL = .one  ∧ eB = .ten  ∧ eD = .zero) ∨
  (eL = .ten  ∧ eB = .zero ∧ eD = .one)

/-- Valid edge-label triple `(eT, eR, eD)` on a downward unit triangle `∇(j, i)`
with vertices `(j, i)`, `(j + 1, i)`, `(j + 1, i + 1)`:
either all `0`, all `1`, or a counterclockwise cyclic shift of `(0, 1, 10)` on `(eD, eR, eT)`. -/
def ValidDown (eT eR eD : PuzzleLabel) : Prop :=
  (eT = .zero ∧ eR = .zero ∧ eD = .zero) ∨
  (eT = .one  ∧ eR = .one  ∧ eD = .one)  ∨
  (eT = .zero ∧ eR = .ten  ∧ eD = .one)  ∨
  (eT = .one  ∧ eR = .zero ∧ eD = .ten)  ∨
  (eT = .ten  ∧ eR = .one  ∧ eD = .zero)

/-- Decidability of `ValidUp`. -/
instance instDecidableValidUp (eL eB eD : PuzzleLabel) : Decidable (ValidUp eL eB eD) := by
  unfold ValidUp
  infer_instance

/-- Decidability of `ValidDown`. -/
instance instDecidableValidDown (eT eR eD : PuzzleLabel) : Decidable (ValidDown eT eR eD) := by
  unfold ValidDown
  infer_instance

/-- A Knutson–Tao–Woodward puzzle of size `n` with binary boundary subsets `(I, J, K)`:
`I` marks the `1`-edges on the bottom side, `J` on the left side, and `K` on the diagonal side.
Edge labels default to `.zero` outside `EdgeIn n`. -/
@[ext]
structure Puzzle (n : ℕ) (I J K : Finset ℕ) : Type where
  /-- Edge labels for vertical (`0`), diagonal (`1`), and horizontal (`2`) edges. -/
  edge : Vtx → Fin 3 → PuzzleLabel
  /-- Edge labels outside `Tri n` are normalized to `.zero`. -/
  off_tri : ∀ p d, ¬ EdgeIn n p d → edge p d = .zero
  /-- Every upward unit triangle `Δ(j, i)` (`0 ≤ j ≤ i < n`) is a valid puzzle piece half. -/
  valid_up : ∀ j i : ℕ, j ≤ i → i < n →
    ValidUp (edge (j, i) 0) (edge (j, (i + 1 : ℕ)) 2) (edge (j, i) 1)
  /-- Every downward unit triangle `∇(j, i)` (`0 ≤ j < i < n`) is a valid puzzle piece half. -/
  valid_down : ∀ j i : ℕ, j < i → i < n →
    ValidDown (edge (j, i) 2) (edge ((j + 1 : ℕ), i) 0) (edge (j, i) 1)
  /-- Left boundary edges `(0, p) → (0, p + 1)` encode `J`. -/
  left_bdry : ∀ p < n, edge (0, p) 0 = if p ∈ J then .one else .zero
  /-- Bottom boundary edges `(q, n) → (q + 1, n)` encode `I`. -/
  bottom_bdry : ∀ q < n, edge (q, n) 2 = if q ∈ I then .one else .zero
  /-- Diagonal boundary edges `(r, r) → (r + 1, r + 1)` encode `K`. -/
  diag_bdry : ∀ r < n, edge (r, r) 1 = if r ∈ K then .one else .zero

/-- The set of puzzles of fixed size `n` and boundary `(I, J, K)` is finite. -/
theorem finite_puzzle (n : ℕ) (I J K : Finset ℕ) : Finite (Puzzle n I J K) := by
  let f : Puzzle n I J K → (triFinset n × Fin 3 → PuzzleLabel) :=
    fun P x => P.edge x.1.1 x.2
  refine Finite.of_injective f fun P Q hPQ => ?_
  ext p d
  by_cases hp : p ∈ Tri n
  · exact congr_fun hPQ (⟨p, mem_triFinset.mpr hp⟩, d)
  · have hnp : ¬ EdgeIn n p d := fun h => hp h.1
    rw [P.off_tri p d hnp, Q.off_tri p d hnp]

/-- `Fintype` instance on `Puzzle n I J K`. -/
noncomputable instance instFintypePuzzle (n : ℕ) (I J K : Finset ℕ) : Fintype (Puzzle n I J K) :=
  @Fintype.ofFinite _ (finite_puzzle n I J K)

namespace Puzzle

variable {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)

/-- Any `.ten`-edge of a puzzle lies strictly in the interior and defines a valid unit rhombus
`RhombIn n p (dirZMod d)` with no coordinate shift. -/
theorem rhombIn_of_ten {p : Vtx} {d : Fin 3} (ht : P.edge p d = .ten) :
    RhombIn n p (dirZMod d) := by
  have hed : EdgeIn n p d := by
    by_contra h
    rw [P.off_tri p d h] at ht
    exact PuzzleLabel.noConfusion ht
  rcases p with ⟨j, i⟩
  match d with
  | ⟨0, _⟩ =>
    change EdgeIn n (j, i) 0 at hed
    rw [edgeIn_zero_iff] at hed
    rw [dirZMod, rhombIn_zero_iff]
    refine ⟨?_, hed.2.1, hed.2.2⟩
    by_contra hlt
    have hj0 : j = 0 := by omega
    subst hj0
    have hlt' : i.toNat < n := by omega
    have hi : (i.toNat : ℤ) = i := by omega
    have hb := P.left_bdry i.toNat hlt'
    rw [hi] at hb
    change P.edge (0, i) 0 = .ten at ht
    rw [ht] at hb
    split_ifs at hb
  | ⟨1, _⟩ =>
    change EdgeIn n (j, i) 1 at hed
    rw [edgeIn_one_iff] at hed
    rw [dirZMod, rhombIn_one_iff]
    refine ⟨hed.1, ?_, hed.2.2⟩
    by_contra hlt
    have hji : j = i := by omega
    subst hji
    have hlt' : j.toNat < n := by omega
    have hj : (j.toNat : ℤ) = j := by omega
    have hb := P.diag_bdry j.toNat hlt'
    rw [hj] at hb
    change P.edge (j, j) 1 = .ten at ht
    rw [ht] at hb
    split_ifs at hb
  | ⟨2, _⟩ =>
    change EdgeIn n (j, i) 2 at hed
    rw [edgeIn_two_iff] at hed
    rw [dirZMod, rhombIn_two_iff]
    refine ⟨hed.1, hed.2.1, ?_⟩
    by_contra hlt
    have hin : i = (n : ℤ) := by omega
    subst hin
    have hlt' : j.toNat < n := by omega
    have hj : (j.toNat : ℤ) = j := by omega
    have hb := P.bottom_bdry j.toNat hlt'
    rw [hj] at hb
    change P.edge (j, (n : ℤ)) 2 = .ten at ht
    rw [ht] at hb
    split_ifs at hb

/-- Finite set of all `.ten`-rhombi `(p, d)` of a puzzle `P`. -/
def rhombi : Finset (Vtx × Fin 3) :=
  (triFinset n ×ˢ (Finset.univ : Finset (Fin 3))).filter fun x => P.edge x.1 x.2 = .ten

/-- Membership in `P.rhombi` is equivalent to `P.edge p d = .ten`. -/
theorem mem_rhombi {p : Vtx} {d : Fin 3} : (p, d) ∈ P.rhombi ↔ P.edge p d = .ten := by
  simp only [rhombi, mem_filter, mem_product, mem_univ, and_true, mem_triFinset]
  constructor
  · exact fun h => h.2
  · intro ht
    refine ⟨?_, ht⟩
    by_contra hnp
    rw [P.off_tri p d (fun h => hnp h.1)] at ht
    exact PuzzleLabel.noConfusion ht

end Puzzle

/-! ### The puzzle-to-Horn rhombus-slack identity -/

/-- Indicator `1` on `.one` and `0` on `.zero` / `.ten`, valued in an additive group `R`. -/
private def oneTerm {R : Type*} [AddCommGroup R] (l : PuzzleLabel) (x : R) : R :=
  if l = .one then x else 0

/-- Oriented edge increment of `h : Vtx → R` along `(p, d)` weighted by `[P.edge p d = .one]`. -/
private def edgeOne {R : Type*} [AddCommGroup R] {n : ℕ} {I J K : Finset ℕ}
    (P : Puzzle n I J K) (h : Vtx → R) (p : Vtx) (d : Fin 3) : R :=
  oneTerm (P.edge p d) (h (p + u (dirZMod d)) - h p)

/-- Contribution of an upward triangle `Δ(j, i)` to the telescoping Horn sum. -/
private def phiUp {R : Type*} [AddCommGroup R] {n : ℕ} {I J K : Finset ℕ}
    (P : Puzzle n I J K) (h : Vtx → R) (j i : ℕ) : R :=
  edgeOne P h (j, i) 0 + edgeOne P h (j, (i + 1 : ℕ)) 2 - edgeOne P h (j, i) 1

/-- Contribution of a downward triangle `∇(j, i)` to the telescoping Horn sum. -/
private def phiDown {R : Type*} [AddCommGroup R] {n : ℕ} {I J K : Finset ℕ}
    (P : Puzzle n I J K) (h : Vtx → R) (j i : ℕ) : R :=
  edgeOne P h (j, i) 1 - edgeOne P h (j, i) 2 - edgeOne P h ((j + 1 : ℕ), i) 0

/-- On an upward triangle `Δ(j, i)`, `phiUp` vanishes on `0`- and `1`-triangles and equals the
`Δ`-half of the rhombus slack on each of the three `.ten`-rhombus orientations. -/
private theorem phiUp_eq_ten_terms {R : Type*} [AddCommGroup R] {n : ℕ} {I J K : Finset ℕ}
    (P : Puzzle n I J K) (h : Vtx → R) {j i : ℕ} (hji : j ≤ i) (hin : i < n) :
    phiUp P h j i =
      (if P.edge (j, i) 0 = .ten then -(h ((j + 1 : ℕ), (i + 1 : ℕ)) - h (j, i)) else 0) +
      (if P.edge (j, i) 1 = .ten then h ((j + 1 : ℕ), (i + 1 : ℕ)) - h (j, (i + 1 : ℕ)) else 0) +
      (if P.edge (j, (i + 1 : ℕ)) 2 = .ten then h (j, (i + 1 : ℕ)) - h (j, i) else 0) := by
  have hv := P.valid_up j i hji hin
  unfold phiUp edgeOne oneTerm dirZMod
  simp only [u_zero, u_one, u_two, Prod.add_def, add_zero, Nat.cast_add, Nat.cast_one]
  rcases hv with ⟨hL, hB, hD⟩ | ⟨hL, hB, hD⟩ | ⟨hL, hB, hD⟩ | ⟨hL, hB, hD⟩ | ⟨hL, hB, hD⟩ <;>
    (simp only [Nat.cast_add, Nat.cast_one] at hL hB hD
     rw [hL, hB, hD]
     simp only [reduceCtorEq, ite_false, ite_true, add_zero, zero_add, sub_zero, zero_sub]
     try abel)

/-- On a downward triangle `∇(j, i)`, `phiDown` vanishes on `0`- and `1`-triangles and equals the
`∇`-half of the rhombus slack on each of the three `.ten`-rhombus orientations. -/
private theorem phiDown_eq_ten_terms {R : Type*} [AddCommGroup R] {n : ℕ} {I J K : Finset ℕ}
    (P : Puzzle n I J K) (h : Vtx → R) {j i : ℕ} (hji : j < i) (hin : i < n) :
    phiDown P h j i =
      (if P.edge ((j + 1 : ℕ), i) 0 = .ten then h ((j + 1 : ℕ), (i + 1 : ℕ)) - h (j, i) else 0) +
      (if P.edge (j, i) 1 = .ten then -(h ((j + 1 : ℕ), i) - h (j, i)) else 0) +
      (if P.edge (j, i) 2 = .ten then -(h ((j + 1 : ℕ), (i + 1 : ℕ)) - h ((j + 1 : ℕ), i)) else 0) := by
  have hv := P.valid_down j i hji hin
  unfold phiDown edgeOne oneTerm dirZMod
  simp only [u_zero, u_one, u_two, Prod.add_def, add_zero, Nat.cast_add, Nat.cast_one]
  rcases hv with ⟨hT, hR, hD⟩ | ⟨hT, hR, hD⟩ | ⟨hT, hR, hD⟩ | ⟨hT, hR, hD⟩ | ⟨hT, hR, hD⟩ <;>
    (simp only [Nat.cast_add, Nat.cast_one] at hT hR hD
     rw [hT, hR, hD]
     simp only [reduceCtorEq, ite_false, ite_true, add_zero, zero_add, sub_zero, zero_sub]
     try abel)

/-- Telescoping of `phiUp + phiDown` over all unit triangles of `Tri n` yields the boundary
`1`-edge sum. -/
private theorem sum_phiUp_add_phiDown {R : Type*} [AddCommGroup R] {n : ℕ} {I J K : Finset ℕ}
    (P : Puzzle n I J K) (h : Vtx → R) :
    (∑ i ∈ range n, ∑ j ∈ range (i + 1), phiUp P h j i) +
      (∑ i ∈ range n, ∑ j ∈ range i, phiDown P h j i) =
    (∑ q ∈ range n, edgeOne P h (q, n) 2) +
      (∑ p ∈ range n, edgeOne P h (0, p) 0) -
      (∑ r ∈ range n, edgeOne P h (r, r) 1) := by
  -- Expand phiUp and phiDown into vertical, horizontal, and diagonal edge sums.
  have hup :
      ∑ i ∈ range n, ∑ j ∈ range (i + 1), phiUp P h j i =
        (∑ i ∈ range n, ∑ j ∈ range (i + 1), edgeOne P h (j, i) 0) +
        (∑ i ∈ range n, ∑ j ∈ range (i + 1), edgeOne P h (j, (i + 1 : ℕ)) 2) -
        (∑ i ∈ range n, ∑ j ∈ range (i + 1), edgeOne P h (j, i) 1) := by
    simp only [phiUp, sum_sub_distrib, sum_add_distrib]
  have hdn :
      ∑ i ∈ range n, ∑ j ∈ range i, phiDown P h j i =
        (∑ i ∈ range n, ∑ j ∈ range i, edgeOne P h (j, i) 1) -
        (∑ i ∈ range n, ∑ j ∈ range i, edgeOne P h (j, i) 2) -
        (∑ i ∈ range n, ∑ j ∈ range i, edgeOne P h ((j + 1 : ℕ), i) 0) := by
    simp only [phiDown, sum_sub_distrib]
  rw [hup, hdn]
  -- 1. Vertical edges cancel except j = 0 (left boundary).
  have hV :
      (∑ i ∈ range n, ∑ j ∈ range (i + 1), edgeOne P h (j, i) 0) -
        (∑ i ∈ range n, ∑ j ∈ range i, edgeOne P h ((j + 1 : ℕ), i) 0) =
      ∑ p ∈ range n, edgeOne P h (0, p) 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_range_succ']
    simp only [Nat.cast_zero]
    abel
  -- 2. Diagonal edges cancel except j = i (diagonal boundary).
  have hD :
      (∑ i ∈ range n, ∑ j ∈ range (i + 1), edgeOne P h (j, i) 1) -
        (∑ i ∈ range n, ∑ j ∈ range i, edgeOne P h (j, i) 1) =
      ∑ r ∈ range n, edgeOne P h (r, r) 1 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_range_succ]
    abel
  -- 3. Horizontal edges telescope in i, leaving only i = n (bottom boundary).
  have hB :
      (∑ i ∈ range n, ∑ j ∈ range (i + 1), edgeOne P h (j, (i + 1 : ℕ)) 2) -
        (∑ i ∈ range n, ∑ j ∈ range i, edgeOne P h (j, i) 2) =
      ∑ q ∈ range n, edgeOne P h (q, n) 2 := by
    let F : ℕ → R := fun i => ∑ j ∈ range i, edgeOne P h (j, i) 2
    have h1 : (∑ i ∈ range n, ∑ j ∈ range (i + 1), edgeOne P h (j, (i + 1 : ℕ)) 2) =
        ∑ i ∈ range n, F (i + 1) := rfl
    have h2 : (∑ i ∈ range n, ∑ j ∈ range i, edgeOne P h (j, i) 2) =
        ∑ i ∈ range n, F i := rfl
    rw [h1, h2, ← sum_sub_distrib, sum_range_sub F n]
    simp [F]
  calc
    (∑ i ∈ range n, ∑ j ∈ range (i + 1), edgeOne P h (j, i) 0) +
        (∑ i ∈ range n, ∑ j ∈ range (i + 1), edgeOne P h (j, (i + 1 : ℕ)) 2) -
        (∑ i ∈ range n, ∑ j ∈ range (i + 1), edgeOne P h (j, i) 1) +
        ((∑ i ∈ range n, ∑ j ∈ range i, edgeOne P h (j, i) 1) -
          (∑ i ∈ range n, ∑ j ∈ range i, edgeOne P h (j, i) 2) -
          (∑ i ∈ range n, ∑ j ∈ range i, edgeOne P h ((j + 1 : ℕ), i) 0))
      = ((∑ i ∈ range n, ∑ j ∈ range (i + 1), edgeOne P h (j, (i + 1 : ℕ)) 2) -
          (∑ i ∈ range n, ∑ j ∈ range i, edgeOne P h (j, i) 2)) +
        ((∑ i ∈ range n, ∑ j ∈ range (i + 1), edgeOne P h (j, i) 0) -
          (∑ i ∈ range n, ∑ j ∈ range i, edgeOne P h ((j + 1 : ℕ), i) 0)) -
        ((∑ i ∈ range n, ∑ j ∈ range (i + 1), edgeOne P h (j, i) 1) -
          (∑ i ∈ range n, ∑ j ∈ range i, edgeOne P h (j, i) 1)) := by abel
    _ = (∑ q ∈ range n, edgeOne P h (q, n) 2) +
          (∑ p ∈ range n, edgeOne P h (0, p) 0) -
          (∑ r ∈ range n, edgeOne P h (r, r) 1) := by rw [hB, hV, hD]

/-- **Puzzle-to-Horn rhombus-slack identity** (Knutson–Tao–Woodward `arXiv:math/0107011v2`, §2).
For any puzzle `P : Puzzle n I J K` with `I, J, K ⊆ range n` and any height function `h : Vtx → R`
with `HasBoundary n lam mu nu h`, the Horn boundary defect equals the sum of the rhombus slacks of
`h` over all `.ten`-rhombi of `P`:
`∑_{q ∈ I} mu q + ∑_{p ∈ J} nu p - ∑_{r ∈ K} lam r = ∑_{(p, d) ∈ P.rhombi} slack h p (dirZMod d)`. -/
theorem puzzle_horn_slack_eq {R : Type*} [AddCommGroup R] {n : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range n) (hJ : J ⊆ range n) (hK : K ⊆ range n)
    (P : Puzzle n I J K) {lam mu nu : ℕ → R} {h : Vtx → R}
    (hb : HasBoundary n lam mu nu h) :
    (∑ q ∈ I, mu q) + (∑ p ∈ J, nu p) - (∑ r ∈ K, lam r) =
      ∑ x ∈ P.rhombi, slack h x.1 (dirZMod x.2) := by
  -- Step 1: Identify the boundary edgeOne sums with ∑ I mu, ∑ J nu, ∑ K lam.
  have hBdryB : ∑ q ∈ range n, edgeOne P h (q, n) 2 = ∑ q ∈ I, mu q := by
    have hsum : ∑ q ∈ range n, edgeOne P h (q, n) 2 =
        ∑ q ∈ range n, if q ∈ I then mu q else 0 := by
      refine sum_congr rfl fun q hq => ?_
      have hqn : q < n := mem_range.mp hq
      unfold edgeOne oneTerm dirZMod
      rw [P.bottom_bdry q hqn]
      simp only [u_two, Prod.add_def, add_zero]
      have h1 := hb.bottom (q + 1) (by omega)
      have h2 := hb.bottom q (by omega)
      rw [show ((q : ℤ) + 1) = ((q + 1 : ℕ) : ℤ) by push_cast; ring, h1, h2, sum_range_succ]
      by_cases hqI : q ∈ I
      · simp only [hqI, ite_true]; abel
      · simp [hqI]
    rw [hsum, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hI]
  have hBdryL : ∑ p ∈ range n, edgeOne P h (0, p) 0 = ∑ p ∈ J, nu p := by
    have hsum : ∑ p ∈ range n, edgeOne P h (0, p) 0 =
        ∑ p ∈ range n, if p ∈ J then nu p else 0 := by
      refine sum_congr rfl fun p hp => ?_
      have hpn : p < n := mem_range.mp hp
      unfold edgeOne oneTerm dirZMod
      rw [P.left_bdry p hpn]
      simp only [u_zero, Prod.add_def, add_zero]
      have h1 := hb.left (p + 1) (by omega)
      have h2 := hb.left p (by omega)
      rw [show ((p : ℤ) + 1) = ((p + 1 : ℕ) : ℤ) by push_cast; ring, h1, h2, sum_range_succ]
      by_cases hpJ : p ∈ J
      · simp only [hpJ, ite_true]; abel
      · simp [hpJ]
    rw [hsum, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hJ]
  have hBdryD : ∑ r ∈ range n, edgeOne P h (r, r) 1 = ∑ r ∈ K, lam r := by
    have hsum : ∑ r ∈ range n, edgeOne P h (r, r) 1 =
        ∑ r ∈ range n, if r ∈ K then lam r else 0 := by
      refine sum_congr rfl fun r hr => ?_
      have hrn : r < n := mem_range.mp hr
      unfold edgeOne oneTerm dirZMod
      rw [P.diag_bdry r hrn]
      simp only [u_one, Prod.add_def]
      have h1 := hb.diag (r + 1) (by omega)
      have h2 := hb.diag r (by omega)
      rw [show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; ring, h1, h2, sum_range_succ]
      by_cases hrK : r ∈ K
      · simp only [hrK, ite_true]; abel
      · simp [hrK]
    rw [hsum, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hK]
  -- Step 2: Expand ∑ phiUp + ∑ phiDown into the three .ten-rhombus slack sums.
  have hSumUp :
      ∑ i ∈ range n, ∑ j ∈ range (i + 1), phiUp P h j i =
        (∑ i ∈ range n, ∑ j ∈ range (i + 1),
          if P.edge (j, i) 0 = .ten then -(h ((j + 1 : ℕ), (i + 1 : ℕ)) - h (j, i)) else 0) +
        (∑ i ∈ range n, ∑ j ∈ range (i + 1),
          if P.edge (j, i) 1 = .ten then h ((j + 1 : ℕ), (i + 1 : ℕ)) - h (j, (i + 1 : ℕ)) else 0) +
        (∑ i ∈ range n, ∑ j ∈ range (i + 1),
          if P.edge (j, (i + 1 : ℕ)) 2 = .ten then h (j, (i + 1 : ℕ)) - h (j, i) else 0) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    exact phiUp_eq_ten_terms P h (by have := mem_range.mp hj; omega) (mem_range.mp hi)
  have hSumDn :
      ∑ i ∈ range n, ∑ j ∈ range i, phiDown P h j i =
        (∑ i ∈ range n, ∑ j ∈ range i,
          if P.edge ((j + 1 : ℕ), i) 0 = .ten then h ((j + 1 : ℕ), (i + 1 : ℕ)) - h (j, i) else 0) +
        (∑ i ∈ range n, ∑ j ∈ range i,
          if P.edge (j, i) 1 = .ten then -(h ((j + 1 : ℕ), i) - h (j, i)) else 0) +
        (∑ i ∈ range n, ∑ j ∈ range i,
          if P.edge (j, i) 2 = .ten then -(h ((j + 1 : ℕ), (i + 1 : ℕ)) - h ((j + 1 : ℕ), i)) else 0) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    exact phiDown_eq_ten_terms P h (mem_range.mp hj) (mem_range.mp hi)
  -- Helper: no .ten on boundary edges.
  have hL0 : ∀ i < n, P.edge (0, i) 0 ≠ .ten := by
    intro i hi
    rw [P.left_bdry i hi]; split_ifs <;> simp
  have hD0 : ∀ i < n, P.edge (i, i) 1 ≠ .ten := by
    intro i hi
    rw [P.diag_bdry i hi]; split_ifs <;> simp
  have hB0 : ∀ j < n, P.edge (j, n) 2 ≠ .ten := by
    intro j hj
    rw [P.bottom_bdry j hj]; split_ifs <;> simp
  -- Pair the Δ and ∇ terms for each direction d ∈ {0, 1, 2}.
  have hS0 :
      (∑ i ∈ range n, ∑ j ∈ range (i + 1),
          if P.edge (j, i) 0 = .ten then -(h ((j + 1 : ℕ), (i + 1 : ℕ)) - h (j, i)) else 0) +
        (∑ i ∈ range n, ∑ j ∈ range i,
          if P.edge ((j + 1 : ℕ), i) 0 = .ten then h ((j + 1 : ℕ), (i + 1 : ℕ)) - h (j, i) else 0) =
      ∑ i ∈ range n, ∑ j ∈ range (i + 1),
        if P.edge (j, i) 0 = .ten then slack h (j, i) 0 else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hin : i < n := mem_range.mp hi
    rw [sum_range_succ' (f := fun j =>
          if P.edge (j, i) 0 = .ten then -(h ((j + 1 : ℕ), (i + 1 : ℕ)) - h (j, i)) else 0),
        sum_range_succ' (f := fun j =>
          if P.edge (j, i) 0 = .ten then slack h (j, i) 0 else 0)]
    simp only [Nat.cast_zero, hL0 i hin, ite_false, add_zero, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [slack_zero_apply]
      have hj1 : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by push_cast; ring
      have hj2 : ((j + 1 : ℕ) : ℤ) + 1 = ((j + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
      have hi1 : (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hj1, hj2, hi1]
      abel
    · simp
  have hS1 :
      (∑ i ∈ range n, ∑ j ∈ range (i + 1),
          if P.edge (j, i) 1 = .ten then h ((j + 1 : ℕ), (i + 1 : ℕ)) - h (j, (i + 1 : ℕ)) else 0) +
        (∑ i ∈ range n, ∑ j ∈ range i,
          if P.edge (j, i) 1 = .ten then -(h ((j + 1 : ℕ), i) - h (j, i)) else 0) =
      ∑ i ∈ range n, ∑ j ∈ range (i + 1),
        if P.edge (j, i) 1 = .ten then slack h (j, i) 1 else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hin : i < n := mem_range.mp hi
    rw [sum_range_succ (f := fun j =>
          if P.edge (j, i) 1 = .ten then h ((j + 1 : ℕ), (i + 1 : ℕ)) - h (j, (i + 1 : ℕ)) else 0),
        sum_range_succ (f := fun j =>
          if P.edge (j, i) 1 = .ten then slack h (j, i) 1 else 0)]
    simp only [hD0 i hin, ite_false, add_zero, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [slack_one_apply]
      have hj1 : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      have hi1 : (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hj1, hi1]
      abel
    · simp
  have hS2 :
      (∑ i ∈ range n, ∑ j ∈ range (i + 1),
          if P.edge (j, (i + 1 : ℕ)) 2 = .ten then h (j, (i + 1 : ℕ)) - h (j, i) else 0) +
        (∑ i ∈ range n, ∑ j ∈ range i,
          if P.edge (j, i) 2 = .ten then -(h ((j + 1 : ℕ), (i + 1 : ℕ)) - h ((j + 1 : ℕ), i)) else 0) =
      ∑ i ∈ range n, ∑ j ∈ range i,
        if P.edge (j, i) 2 = .ten then slack h (j, i) 2 else 0 := by
    -- Shift the first sum: i + 1 = n vanishes by hB0, i = 0 in the second sum is empty.
    cases n with
    | zero => simp
    | succ m =>
      rw [sum_range_succ (f := fun i => ∑ j ∈ range (i + 1),
            if P.edge (j, (i + 1 : ℕ)) 2 = .ten then h (j, (i + 1 : ℕ)) - h (j, i) else 0)]
      have hlast : (∑ j ∈ range (m + 1),
            if P.edge (j, (m + 1 : ℕ)) 2 = .ten then h (j, (m + 1 : ℕ)) - h (j, m) else 0) = 0 :=
        sum_eq_zero fun j hj => by
          have hne : P.edge (j, ((m + 1 : ℕ) : ℤ)) 2 ≠ .ten := hB0 j (mem_range.mp hj)
          rw [ite_eq_right (fun hc => False.elim (hne hc))]
      rw [hlast, add_zero]
      rw [sum_range_succ' (f := fun i => ∑ j ∈ range i,
            if P.edge (j, i) 2 = .ten then -(h ((j + 1 : ℕ), (i + 1 : ℕ)) - h ((j + 1 : ℕ), i)) else 0),
          sum_range_succ' (f := fun i => ∑ j ∈ range i,
            if P.edge (j, i) 2 = .ten then slack h (j, i) 2 else 0)]
      simp only [range_zero, sum_empty, add_zero, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [slack_two_apply]
        have hj1 : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
        have hi0 : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by push_cast; ring
        have hi1 : ((i + 1 : ℕ) : ℤ) + 1 = ((i + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hj1, hi0, hi1]
        abel
      · simp
  -- Step 3: Match the sum over P.rhombi with the sum of the three direction sums.
  have hRhombi :
      ∑ x ∈ P.rhombi, slack h x.1 (dirZMod x.2) =
        (∑ i ∈ range n, ∑ j ∈ range (i + 1),
          if P.edge (j, i) 0 = .ten then slack h (j, i) 0 else 0) +
        (∑ i ∈ range n, ∑ j ∈ range (i + 1),
          if P.edge (j, i) 1 = .ten then slack h (j, i) 1 else 0) +
        (∑ i ∈ range n, ∑ j ∈ range i,
          if P.edge (j, i) 2 = .ten then slack h (j, i) 2 else 0) := by
    rw [Puzzle.rhombi, sum_filter, sum_product]
    simp only [Fin.sum_univ_three]
    -- Helper to rewrite ∑ v ∈ triFinset n, F v into ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1), F (j, i).
    have hTriSum : ∀ F : Vtx → R,
        ∑ v ∈ triFinset n, F v = ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1), F (j, i) := by
      intro F
      rw [triFinset, sum_image]
      · rw [sum_filter, sum_product_right]
        refine sum_congr rfl fun i hi => ?_
        have hin : i < n + 1 := mem_range.mp hi
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [mem_filter, mem_range]
        omega
      · intro a _ b _ hab
        simp only [Prod.mk.injEq, Nat.cast_inj] at hab
        exact Prod.ext hab.1 hab.2
    simp only [sum_add_distrib, dirZMod, hTriSum]
    -- Drop i = n from d = 0, d = 1, d = 2, and j = i from d = 2 (no .ten there).
    have h0n : (∑ j ∈ range (n + 1), if P.edge (j, n) 0 = .ten then slack h (j, n) 0 else 0) = 0 :=
      sum_eq_zero fun j _ => by
        have hne : ¬ EdgeIn n (j, n) 0 := by rw [edgeIn_zero_iff]; omega
        simp [P.off_tri _ _ hne]
    have h1n : (∑ j ∈ range (n + 1), if P.edge (j, n) 1 = .ten then slack h (j, n) 1 else 0) = 0 :=
      sum_eq_zero fun j _ => by
        have hne : ¬ EdgeIn n (j, n) 1 := by rw [edgeIn_one_iff]; omega
        simp [P.off_tri _ _ hne]
    have h2n : (∑ j ∈ range (n + 1), if P.edge (j, n) 2 = .ten then slack h (j, n) 2 else 0) = 0 :=
      sum_eq_zero fun j hj => by
        have hjn : j ≤ n := by have := mem_range.mp hj; omega
        by_cases hlt : j < n
        · simp [hB0 j hlt]
        · have hne : ¬ EdgeIn n (j, n) 2 := by rw [edgeIn_two_iff]; omega
          simp [P.off_tri _ _ hne]
    have h2diag : ∀ i ∈ range n,
        (∑ j ∈ range (i + 1), if P.edge (j, i) 2 = .ten then slack h (j, i) 2 else 0) =
        ∑ j ∈ range i, if P.edge (j, i) 2 = .ten then slack h (j, i) 2 else 0 := by
      intro i _
      rw [sum_range_succ]
      have hne : ¬ EdgeIn n (i, i) 2 := by rw [edgeIn_two_iff]; omega
      simp [P.off_tri _ _ hne]
    rw [sum_range_succ (f := fun i => ∑ j ∈ range (i + 1),
          if P.edge (j, i) 0 = .ten then slack h (j, i) 0 else 0), h0n, add_zero,
        sum_range_succ (f := fun i => ∑ j ∈ range (i + 1),
          if P.edge (j, i) 1 = .ten then slack h (j, i) 1 else 0), h1n, add_zero,
        sum_range_succ (f := fun i => ∑ j ∈ range (i + 1),
          if P.edge (j, i) 2 = .ten then slack h (j, i) 2 else 0), h2n, add_zero,
        sum_congr rfl h2diag]
  -- Combine Steps 1, 2, 3.
  have htel := sum_phiUp_add_phiDown P h
  rw [hBdryB, hBdryL, hBdryD, hSumUp, hSumDn] at htel
  rw [hRhombi, ← hS0, ← hS1, ← hS2, ← htel]
  abel

/-- Any puzzle `P : Puzzle n I J K` certifies the Horn inequality
`∑_{r ∈ K} lam r ≤ ∑_{q ∈ I} mu q + ∑_{p ∈ J} nu p` for every hive `h` of rank `n`. -/
theorem horn_inequality_of_puzzle {R : Type*} [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    {n : ℕ} {I J K : Finset ℕ} (hI : I ⊆ range n) (hJ : J ⊆ range n) (hK : K ⊆ range n)
    (P : Puzzle n I J K) {lam mu nu : ℕ → R} {h : Vtx → R}
    (hh : IsHiveOver n h) (hb : HasBoundary n lam mu nu h) :
    ∑ r ∈ K, lam r ≤ (∑ q ∈ I, mu q) + ∑ p ∈ J, nu p := by
  have hnonneg : 0 ≤ (∑ q ∈ I, mu q) + (∑ p ∈ J, nu p) - (∑ r ∈ K, lam r) := by
    rw [puzzle_horn_slack_eq hI hJ hK P hb]
    exact sum_nonneg fun x hx => hh x.1 (dirZMod x.2) (P.rhombIn_of_ten (P.mem_rhombi.mp hx))
  exact sub_nonneg.mp hnonneg

/-- On a tight Horn face (`∑_K lam = ∑_I mu + ∑_J nu`), every `.ten`-rhombus of any puzzle
`P : Puzzle n I J K` is flat in every hive `h` with boundary `(lam, mu, nu)`. -/
theorem flat_of_puzzle_tight {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {n : ℕ} {I J K : Finset ℕ} (hI : I ⊆ range n) (hJ : J ⊆ range n) (hK : K ⊆ range n)
    (P : Puzzle n I J K) {lam mu nu : ℕ → R} {h : Vtx → R}
    (hh : IsHiveOver n h) (hb : HasBoundary n lam mu nu h)
    (htight : ∑ r ∈ K, lam r = (∑ q ∈ I, mu q) + ∑ p ∈ J, nu p)
    {p : Vtx} {d : Fin 3} (ht : P.edge p d = .ten) :
    slack h p (dirZMod d) = 0 := by
  have hsum : ∑ x ∈ P.rhombi, slack h x.1 (dirZMod x.2) = 0 := by
    rw [← puzzle_horn_slack_eq hI hJ hK P hb, htight, sub_self]
  exact (sum_eq_zero_iff_of_nonneg fun x hx =>
    hh x.1 (dirZMod x.2) (P.rhombIn_of_ten (P.mem_rhombi.mp hx))).mp hsum (p, d)
      (P.mem_rhombi.mpr ht)

/-! ### Horn partitions `hornPart` -/

/-- The Grassmannian partition `p(I)` attached to a finite set `I ⊆ ℕ` of zero-based row indices:
for `I = {a_0 < a_1 < … < a_{k-1}}`, its parts in weakly decreasing order are
`a_{k-1} - (k - 1) ≥ … ≥ a_1 - 1 ≥ a_0 - 0`.
Uses the exact same definition as `UnionCorr.KTT.hornPart` in `StanleyConj/GenKTT.lean` so the two
are definitionally equal. -/
def hornPart (I : Finset ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens
    ((((I.sort (· ≤ ·)).mapIdx fun a i => i - a : List ℕ) : Multiset ℕ).sort (· ≥ ·))
    (Multiset.pairwise_sort _ _).sortedGE

/-- The increasing list of shifted parts `a_t - t` for `I = {a_0 < a_1 < … < a_{k-1}}` is
weakly increasing (`SortedLE`). -/
private theorem hornPart_mapIdx_pairwise (I : Finset ℕ) :
    ((I.sort (· ≤ ·)).mapIdx fun a i => i - a).Pairwise (· ≤ ·) := by
  have hle : (I.sort (· ≤ ·)).Pairwise (· ≤ ·) := I.pairwise_sort (· ≤ ·)
  have hnd : (I.sort (· ≤ ·)).Nodup := I.sort_nodup (· ≤ ·)
  have hlt : (I.sort (· ≤ ·)).Pairwise (· < ·) :=
    (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  rw [List.pairwise_iff_getElem] at hlt ⊢
  intro p q hp hq hpq
  simp only [List.length_mapIdx] at hp hq
  simp only [List.getElem_mapIdx]
  have hgap : ∀ d : ℕ, (hpd : p + d < (I.sort (· ≤ ·)).length) →
      (I.sort (· ≤ ·))[p] + d ≤ (I.sort (· ≤ ·))[p + d]'hpd := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hpd
      have h1 := ih (by omega)
      have h2 := hlt (p + d) (p + (d + 1)) (by omega) hpd (by omega)
      omega
  have := hgap (q - p) (by omega)
  have heq : (I.sort (· ≤ ·))[p + (q - p)]'(by omega) = (I.sort (· ≤ ·))[q]'hq := by
    congr 1; omega
  rw [heq] at this
  omega

/-- The sorted-descending list used by `hornPart I` is the reverse of
`(I.sort (· ≤ ·)).mapIdx (fun a i => i - a)`. -/
private theorem hornPart_sort_eq_reverse (I : Finset ℕ) :
    ((((I.sort (· ≤ ·)).mapIdx fun a i => i - a : List ℕ) : Multiset ℕ).sort (· ≥ ·)) =
      ((I.sort (· ≤ ·)).mapIdx fun a i => i - a).reverse := by
  set L := (I.sort (· ≤ ·)).mapIdx fun a i => i - a
  have hpair : L.Pairwise (· ≤ ·) := hornPart_mapIdx_pairwise I
  have hrev : L.reverse.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr hpair
  have hperm : ((L : Multiset ℕ).sort (· ≥ ·)).Perm L.reverse :=
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (L : Multiset ℕ) (· ≥ ·))).trans
      (List.reverse_perm L).symm
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hrev

/-- The length of `hornPart I` is at most `I.card`. -/
theorem hornPart_length_le (I : Finset ℕ) : (hornPart I).length ≤ I.card := by
  by_contra hlt
  push Not at hlt
  have hm : (I.card, 0) ∈ hornPart I := YoungDiagram.mem_iff_lt_colLen.mpr hlt
  obtain ⟨hi, _⟩ := YoungDiagram.mem_ofRowLens.mp hm
  have hlen :
      ((((I.sort (· ≤ ·)).mapIdx fun a i => i - a : List ℕ) : Multiset ℕ).sort (· ≥ ·)).length =
        I.card := by
    rw [hornPart_sort_eq_reverse]
    simp [Finset.length_sort]
  omega

/-- Explicit row-length formula for `hornPart I` in terms of the order embedding
`I.orderEmbOfFin hI`: for `t : Fin k`,
`(hornPart I).rowLen (k - 1 - t) = I.orderEmbOfFin hI t - t`. -/
theorem hornPart_rowLen_rev {I : Finset ℕ} {k : ℕ} (hI : I.card = k) (t : Fin k) :
    (hornPart I).rowLen (k - 1 - t.val) = I.orderEmbOfFin hI t - t.val := by
  unfold hornPart
  set w := ((((I.sort (· ≤ ·)).mapIdx fun a i => i - a : List ℕ) : Multiset ℕ).sort (· ≥ ·))
  have hsort : w = ((I.sort (· ≤ ·)).mapIdx fun a i => i - a).reverse :=
    hornPart_sort_eq_reverse I
  have hwlen : w.length = k := by
    rw [hsort]
    simp [Finset.length_sort, hI]
  have hidx : k - 1 - t.val < w.length := by omega
  have hrow := YoungDiagram.rowLen_ofRowLens (w := w) (hw := (Multiset.pairwise_sort _ _).sortedGE)
    ⟨k - 1 - t.val, hidx⟩
  dsimp only at hrow
  rw [hrow, Fin.getElem_fin]
  have hget : w[k - 1 - t.val]'hidx =
      (((I.sort (· ≤ ·)).mapIdx fun a i => i - a).reverse)[k - 1 - t.val]'(by
        simp [Finset.length_sort, hI]; omega) := by
    congr 1
  rw [hget]
  simp only [List.getElem_reverse, List.length_mapIdx, Finset.length_sort, hI]
  have hsub : k - 1 - (k - 1 - t.val) = t.val := by omega
  have hmap : (((I.sort (· ≤ ·)).mapIdx fun a i => i - a)[k - 1 - (k - 1 - t.val)]'(by
      simp [Finset.length_sort, hI]; omega)) =
      (I.sort (· ≤ ·))[t.val]'(by simp [Finset.length_sort, hI]) - t.val := by
    simp only [hsub, List.getElem_mapIdx]
  rw [hmap]
  have he : (I.sort (· ≤ ·))[t.val]'(by simp [Finset.length_sort, hI]) =
      I.orderEmbOfFin hI t := by
    rw [Finset.orderEmbOfFin_apply]
    rfl
  rw [he]

/-- Explicit row-length formula for `hornPart I` at index `r < k`. -/
theorem hornPart_rowLen {I : Finset ℕ} {k : ℕ} (hI : I.card = k) (r : Fin k) :
    (hornPart I).rowLen r.val =
      I.orderEmbOfFin hI ⟨k - 1 - r.val, by omega⟩ - (k - 1 - r.val) := by
  have h := hornPart_rowLen_rev hI ⟨k - 1 - r.val, by omega⟩
  simpa [show k - 1 - (k - 1 - r.val) = r.val by omega] using h

/-- If `I ⊆ range n` and `I.card = k`, every row of `hornPart I` has length at most `n - k`. -/
theorem hornPart_rowLen_le {I : Finset ℕ} {k n : ℕ} (hI : I ⊆ range n) (hcard : I.card = k)
    (r : ℕ) : (hornPart I).rowLen r ≤ n - k := by
  by_cases hr : r < k
  · rw [hornPart_rowLen hcard ⟨r, hr⟩]
    set t : Fin k := ⟨k - 1 - r, by omega⟩
    have hgap : ∀ d : ℕ, (hd : t.val + d < k) →
        I.orderEmbOfFin hcard t + d ≤ I.orderEmbOfFin hcard ⟨t.val + d, hd⟩ := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 : I.orderEmbOfFin hcard ⟨t.val + d, by omega⟩ <
            I.orderEmbOfFin hcard ⟨t.val + (d + 1), hd⟩ :=
          (I.orderEmbOfFin hcard).strictMono (by show t.val + d < t.val + (d + 1); omega)
        omega
    have hlast := hgap (k - 1 - t.val) (by omega)
    have hmem : I.orderEmbOfFin hcard ⟨t.val + (k - 1 - t.val), by omega⟩ ∈ I :=
      Finset.orderEmbOfFin_mem I hcard _
    have hlt : I.orderEmbOfFin hcard ⟨t.val + (k - 1 - t.val), by omega⟩ < n :=
      mem_range.mp (hI hmem)
    have htval : t.val = k - 1 - r := rfl
    dsimp only at *
    omega
  · have hlen : (hornPart I).length ≤ k := (hornPart_length_le I).trans hcard.le
    have hzero : (hornPart I).rowLen r = 0 := by
      by_contra hne
      have hmem : (r, 0) ∈ hornPart I := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      have hrlt : r < (hornPart I).length := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega
    omega

/-! ### Convex hives and the reversal involution on `Tri k` -/

/-- A height function `g : Vtx → ℤ` is a convex integer hive on `Tri k` if `-g` is an integer hive,
i.e., `slack g p m ≤ 0` on every rhombus `RhombIn k p m`. -/
def IsConvexHive (k : ℕ) (g : Vtx → ℤ) : Prop :=
  ∀ p m, RhombIn k p m → slack g p m ≤ 0

/-- Convex integer hives of rank `k` whose boundary increments are the reversed parts
`α_{k-1-q}` (bottom), `β_{k-1-p}` (left), and `γ_{k-1-r}` (diagonal). -/
abbrev ConvexHive (k : ℕ) (α β γ : YoungDiagram) : Type :=
  {g : Vtx → ℤ // IsConvexHive k g ∧
    HasBoundary k
      (fun r => (γ.rowLen (k - 1 - r) : ℤ))
      (fun q => (α.rowLen (k - 1 - q) : ℤ))
      (fun p => (β.rowLen (k - 1 - p) : ℤ)) g}

/-- The order-reversing involution `τ(j, i) = (k - i, k - j)` of `Tri k`. -/
def triRev (k : ℕ) (v : Vtx) : Vtx :=
  ((k : ℤ) - v.2, (k : ℤ) - v.1)

/-- `triRev k` is an involution. -/
theorem triRev_invol (k : ℕ) (v : Vtx) : triRev k (triRev k v) = v := by
  rcases v with ⟨j, i⟩
  simp [triRev]

/-- `triRev k` preserves `Tri k`. -/
theorem triRev_mem_tri {k : ℕ} {v : Vtx} : triRev k v ∈ Tri k ↔ v ∈ Tri k := by
  rcases v with ⟨j, i⟩
  simp only [triRev, Tri, Set.mem_ofPred_eq]
  omega

/-- The reversal map sending `h : Vtx → ℤ` on `Tri k` to `g(j, i) = h(k, k) - h(k - i, k - j)`
(extended by `0` outside `Tri k`). -/
def revHeight (k : ℕ) (h : Vtx → ℤ) (v : Vtx) : ℤ :=
  if v ∈ Tri k then h ((k : ℤ), (k : ℤ)) - h (triRev k v) else 0

/-- `revHeight k` reverses the sign of all three canonical slacks (`0 ↔ 2`, `1 ↔ 1`). -/
theorem slack_revHeight_zero {k : ℕ} {h : Vtx → ℤ} {j i : ℤ} (hr : RhombIn k (j, i) 0) :
    slack (revHeight k h) (j, i) 0 = -slack h ((k : ℤ) - i - 1, (k : ℤ) - j) 2 := by
  rw [rhombIn_zero_iff] at hr
  have hv1 : (j, i) ∈ Tri k := ⟨by omega, by omega, by omega⟩
  have hv2 : (j, i + 1) ∈ Tri k := ⟨by omega, by omega, by omega⟩
  have hv3 : (j + 1, i + 1) ∈ Tri k := ⟨by omega, by omega, by omega⟩
  have hv4 : (j - 1, i) ∈ Tri k := ⟨by omega, by omega, by omega⟩
  rw [slack_zero_apply, slack_two_apply]
  simp only [revHeight, hv1, hv2, hv3, hv4, ite_true, triRev]
  have e1 : (k : ℤ) - i - 1 + 1 = (k : ℤ) - i := by ring
  have e2 : (k : ℤ) - j - 1 = (k : ℤ) - (j + 1) := by ring
  have e3 : (k : ℤ) - j + 1 = (k : ℤ) - (j - 1) := by ring
  have e4 : (k : ℤ) - (i + 1) = (k : ℤ) - i - 1 := by ring
  rw [e1, e2, e3, e4]
  ring

/-- `revHeight k` negates `slack _ _ 1` at the reflected rhombus. -/
theorem slack_revHeight_one {k : ℕ} {h : Vtx → ℤ} {j i : ℤ} (hr : RhombIn k (j, i) 1) :
    slack (revHeight k h) (j, i) 1 = -slack h ((k : ℤ) - i - 1, (k : ℤ) - j - 1) 1 := by
  rw [rhombIn_one_iff] at hr
  have hv1 : (j, i) ∈ Tri k := ⟨by omega, by omega, by omega⟩
  have hv2 : (j + 1, i + 1) ∈ Tri k := ⟨by omega, by omega, by omega⟩
  have hv3 : (j + 1, i) ∈ Tri k := ⟨by omega, by omega, by omega⟩
  have hv4 : (j, i + 1) ∈ Tri k := ⟨by omega, by omega, by omega⟩
  rw [slack_one_apply, slack_one_apply]
  simp only [revHeight, hv1, hv2, hv3, hv4, ite_true, triRev]
  have e1 : (k : ℤ) - i - 1 + 1 = (k : ℤ) - i := by ring
  have e2 : (k : ℤ) - j - 1 + 1 = (k : ℤ) - j := by ring
  have e3 : (k : ℤ) - (i + 1) = (k : ℤ) - i - 1 := by ring
  have e4 : (k : ℤ) - (j + 1) = (k : ℤ) - j - 1 := by ring
  rw [e1, e2, e3, e4]
  ring

/-- `revHeight k` negates `slack _ _ 2` into `slack _ _ 0` at the reflected rhombus. -/
theorem slack_revHeight_two {k : ℕ} {h : Vtx → ℤ} {j i : ℤ} (hr : RhombIn k (j, i) 2) :
    slack (revHeight k h) (j, i) 2 = -slack h ((k : ℤ) - i, (k : ℤ) - j - 1) 0 := by
  rw [rhombIn_two_iff] at hr
  have hv1 : (j, i) ∈ Tri k := ⟨by omega, by omega, by omega⟩
  have hv2 : (j + 1, i) ∈ Tri k := ⟨by omega, by omega, by omega⟩
  have hv3 : (j, i - 1) ∈ Tri k := ⟨by omega, by omega, by omega⟩
  have hv4 : (j + 1, i + 1) ∈ Tri k := ⟨by omega, by omega, by omega⟩
  rw [slack_two_apply, slack_zero_apply]
  simp only [revHeight, hv1, hv2, hv3, hv4, ite_true, triRev]
  have e1 : (k : ℤ) - j - 1 + 1 = (k : ℤ) - j := by ring
  have e2 : (k : ℤ) - i + 1 = (k : ℤ) - (i - 1) := by ring
  have e3 : (k : ℤ) - i - 1 = (k : ℤ) - (i + 1) := by ring
  have e4 : (k : ℤ) - (j + 1) = (k : ℤ) - j - 1 := by ring
  rw [e1, e2, e3, e4]
  ring

/-- Sum of reversed prefix `∑_{p < i} f (k - 1 - p) = ∑_{p < k} f p - ∑_{p < k - i} f p`. -/
private theorem sum_range_rev {k i : ℕ} (hik : i ≤ k) (f : ℕ → ℤ) :
    ∑ p ∈ range i, f (k - 1 - p) = (∑ p ∈ range k, f p) - ∑ p ∈ range (k - i), f p := by
  have hsplit : ∑ p ∈ range k, f p =
      (∑ p ∈ range (k - i), f p) + ∑ p ∈ range i, f (k - i + p) := by
    have := Finset.sum_range_add f (k - i) i
    rwa [show k - i + i = k by omega] at this
  have hrev : ∑ p ∈ range i, f (k - 1 - p) = ∑ p ∈ range i, f (k - i + p) := by
    rw [← Finset.sum_range_reflect (fun p => f (k - i + p)) i]
    refine sum_congr rfl fun p hp => ?_
    have hpi : p < i := mem_range.mp hp
    congr 1
    omega
  omega

/-- `revHeight k` transforms `HasBoundary k lam mu nu h` into reversed boundary data with
`mu` and `nu` swapped. -/
theorem hasBoundary_revHeight {k : ℕ} {lam mu nu : ℕ → ℤ} {h : Vtx → ℤ}
    (hb : HasBoundary k lam mu nu h) :
    HasBoundary k (fun r => lam (k - 1 - r)) (fun q => nu (k - 1 - q)) (fun p => mu (k - 1 - p))
      (revHeight k h) where
  left i hi := by
    have hv : ((0 : ℤ), (i : ℤ)) ∈ Tri k := ⟨by omega, by omega, by omega⟩
    simp only [revHeight, hv, ite_true, triRev, sub_zero]
    rw [show (k : ℤ) - (i : ℤ) = ((k - i : ℕ) : ℤ) by omega, hb.bottom k le_rfl,
      hb.bottom (k - i) (by omega), sum_range_rev hi mu]
    ring
  diag i hi := by
    have hv : ((i : ℤ), (i : ℤ)) ∈ Tri k := ⟨by omega, by omega, by omega⟩
    simp only [revHeight, hv, ite_true, triRev]
    rw [show (k : ℤ) - (i : ℤ) = ((k - i : ℕ) : ℤ) by omega, hb.diag k le_rfl,
      hb.diag (k - i) (by omega), sum_range_rev hi lam]
  bottom j hj := by
    have hv : ((j : ℤ), (k : ℤ)) ∈ Tri k := ⟨by omega, by omega, by omega⟩
    simp only [revHeight, hv, ite_true, triRev, sub_self]
    rw [show (k : ℤ) - (j : ℤ) = ((k - j : ℕ) : ℤ) by omega, hb.bottom k le_rfl,
      hb.left (k - j) (by omega), sum_range_rev le_rfl mu, sum_range_rev hj nu]
    simp only [Nat.sub_self, range_zero, sum_empty, sub_zero]
    ring
  off_tri v hv := by simp [revHeight, hv]

/-- `revHeight k` is an involution on functions with `h (0, 0) = 0` and zero outside `Tri k`. -/
theorem revHeight_invol {k : ℕ} {h : Vtx → ℤ} (h0 : h (0, 0) = 0)
    (hoff : ∀ v, v ∉ Tri k → h v = 0) :
    revHeight k (revHeight k h) = h := by
  funext v
  by_cases hv : v ∈ Tri k
  · have hkk : ((k : ℤ), (k : ℤ)) ∈ Tri k := ⟨by omega, by omega, by omega⟩
    have htr : triRev k v ∈ Tri k := triRev_mem_tri.mpr hv
    simp only [revHeight, hv, hkk, htr, ite_true, triRev_invol]
    have hrevkk : triRev k ((k : ℤ), (k : ℤ)) = (0, 0) := by simp [triRev]
    rw [hrevkk, h0]
    ring
  · rw [revHeight, ite_eq_right (fun hc => False.elim (hv hc)), hoff v hv]

/-- `IsConvexHive k g ↔ IsIntHive k (-g)` (using the three canonical directions). -/
theorem isConvexHive_iff_three {k : ℕ} {g : Vtx → ℤ} :
    IsConvexHive k g ↔
      (∀ p, RhombIn k p 0 → slack g p 0 ≤ 0) ∧
      (∀ p, RhombIn k p 1 → slack g p 1 ≤ 0) ∧
      (∀ p, RhombIn k p 2 → slack g p 2 ≤ 0) := by
  have hneg : ∀ p m, slack (-g) p m = -slack g p m := by
    intro p m; unfold slack; simp; abel
  constructor
  · intro hg
    exact ⟨fun p hr => hg p 0 hr, fun p hr => hg p 1 hr, fun p hr => hg p 2 hr⟩
  · rintro ⟨h0, h1, h2⟩ p m hr
    have hh : IsIntHive k (-g) := by
      unfold IsIntHive
      rw [isHiveOver_iff_three]
      refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
      · rw [hneg]; linarith [h0 q hq]
      · rw [hneg]; linarith [h1 q hq]
      · rw [hneg]; linarith [h2 q hq]
    have := hh p m hr
    rw [hneg] at this
    linarith

/-- Reversing an integer hive yields a convex integer hive. -/
theorem isConvexHive_revHeight {k : ℕ} {h : Vtx → ℤ} (hh : IsIntHive k h) :
    IsConvexHive k (revHeight k h) := by
  rw [isConvexHive_iff_three]
  refine ⟨fun p hr => ?_, fun p hr => ?_, fun p hr => ?_⟩
  · rcases p with ⟨j, i⟩
    rw [slack_revHeight_zero hr]
    rw [rhombIn_zero_iff] at hr
    have hr' : RhombIn k ((k : ℤ) - i - 1, (k : ℤ) - j) 2 := by rw [rhombIn_two_iff]; omega
    linarith [hh _ 2 hr']
  · rcases p with ⟨j, i⟩
    rw [slack_revHeight_one hr]
    rw [rhombIn_one_iff] at hr
    have hr' : RhombIn k ((k : ℤ) - i - 1, (k : ℤ) - j - 1) 1 := by rw [rhombIn_one_iff]; omega
    linarith [hh _ 1 hr']
  · rcases p with ⟨j, i⟩
    rw [slack_revHeight_two hr]
    rw [rhombIn_two_iff] at hr
    have hr' : RhombIn k ((k : ℤ) - i, (k : ℤ) - j - 1) 0 := by rw [rhombIn_zero_iff]; omega
    linarith [hh _ 0 hr']

/-- Reversing a convex integer hive yields an integer hive. -/
theorem isIntHive_revHeight {k : ℕ} {g : Vtx → ℤ} (hg : IsConvexHive k g) :
    IsIntHive k (revHeight k g) := by
  unfold IsIntHive
  rw [isHiveOver_iff_three]
  refine ⟨fun p hr => ?_, fun p hr => ?_, fun p hr => ?_⟩
  · rcases p with ⟨j, i⟩
    rw [slack_revHeight_zero hr]
    rw [rhombIn_zero_iff] at hr
    have hr' : RhombIn k ((k : ℤ) - i - 1, (k : ℤ) - j) 2 := by rw [rhombIn_two_iff]; omega
    linarith [hg _ 2 hr']
  · rcases p with ⟨j, i⟩
    rw [slack_revHeight_one hr]
    rw [rhombIn_one_iff] at hr
    have hr' : RhombIn k ((k : ℤ) - i - 1, (k : ℤ) - j - 1) 1 := by rw [rhombIn_one_iff]; omega
    linarith [hg _ 1 hr']
  · rcases p with ⟨j, i⟩
    rw [slack_revHeight_two hr]
    rw [rhombIn_two_iff] at hr
    have hr' : RhombIn k ((k : ℤ) - i, (k : ℤ) - j - 1) 0 := by rw [rhombIn_zero_iff]; omega
    linarith [hg _ 0 hr']

/-- Bijection `IntHive k β α γ ≃ ConvexHive k α β γ` given by `revHeight k`. -/
def intHiveEquivConvexHive (k : ℕ) (α β γ : YoungDiagram) :
    IntHive k β α γ ≃ ConvexHive k α β γ where
  toFun h := ⟨revHeight k h.1, isConvexHive_revHeight h.2.1, hasBoundary_revHeight h.2.2⟩
  invFun g :=
    ⟨revHeight k g.1, isIntHive_revHeight g.2.1, by
      have hb := hasBoundary_revHeight g.2.2
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun j hj => ?_, hb.off_tri⟩
      · rw [hb.left i hi]
        refine sum_congr rfl fun p hp => ?_
        have hpk : p < k := by have := mem_range.mp hp; omega
        rw [show k - 1 - (k - 1 - p) = p by omega]
      · rw [hb.diag i hi]
        refine sum_congr rfl fun p hp => ?_
        have hpk : p < k := by have := mem_range.mp hp; omega
        rw [show k - 1 - (k - 1 - p) = p by omega]
      · rw [hb.bottom j hj]
        congr 1
        · refine sum_congr rfl fun p hp => ?_
          have hpk : p < k := mem_range.mp hp
          rw [show k - 1 - (k - 1 - p) = p by omega]
        · refine sum_congr rfl fun q hq => ?_
          have hqk : q < k := by have := mem_range.mp hq; omega
          rw [show k - 1 - (k - 1 - q) = q by omega]⟩
  left_inv h := by
    apply Subtype.ext
    have h0 : h.1 (0, 0) = 0 := by simpa using h.2.2.left 0 (Nat.zero_le k)
    exact revHeight_invol h0 h.2.2.off_tri
  right_inv g := by
    apply Subtype.ext
    have h0 : g.1 (0, 0) = 0 := by simpa using g.2.2.left 0 (Nat.zero_le k)
    exact revHeight_invol h0 g.2.2.off_tri

end Hive
