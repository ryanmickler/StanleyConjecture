import StanleyConj.HivePuzzleBijection

/-!
# KTW Puzzle Rigidity and Gentle Loops

This module formalizes Section 4 (Gentle loops vs. rigid puzzles) and Proposition 4
(rhombus count) of Allen Knutson, Terence Tao, and Christopher Woodward,
*The honeycomb model of GL(n) tensor products II: Puzzles determine facets of the
Littlewood-Richardson cone*, [arXiv:math/0107011v2](https://arxiv.org/abs/math/0107011v2).

All geometric definitions use the `TriGrid` (`Vtx`, `u : ZMod 6 → Vtx`, `slack`,
`Tri`, `Inner`, `RhombIn`) conventions aligned with
`AFPublic.Shared.Combinatorics.TriangularGrid.{Defs,Basic}`.

## Main results

* `Hive.Puzzle.card_rhombi` (KTW Proposition 4): every puzzle `P : Puzzle n I J K` with
  `#I = #J = #K = k` has `P.rhombi.card = k * (n - k)`.
* `Hive.Puzzle.eq_of_rhombi_eq`: a puzzle is uniquely determined by its boundary and its
  set of `.ten` (rhombus-diagonal) edges.
* `Hive.exists_height_of_hexagon`: any symmetric integer slack assignment on `Tri n`
  satisfying the hexagon identity at every interior vertex integrates to a height function
  `w : Vtx → ℤ`.
* `Hive.Puzzle.exists_witness_hive`: a puzzle with no gentle loops admits an integer hive
  `w : Vtx → ℤ` whose flat rhombi are those with diagonal label `.ten`.
* `Hive.Puzzle.rigid_of_no_gentle_loop` (KTW Theorem 6): a puzzle with no gentle loop is
  rigid (`∀ Q : Puzzle n I J K, Q = P`).
-/

noncomputable section

open Finset TriGrid

namespace Hive

/-! ### 0. Basic `TriGrid` and `PuzzleLabel` helpers -/

/-- Every interior vertex of `Tri n` lies in `Tri n`. -/
lemma inner_subset_tri {n : ℕ} {p : Vtx} (hp : p ∈ TriGrid.Inner n) : p ∈ Tri n :=
  ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

/-- Every neighbor `p + u k` of an interior vertex `p ∈ TriGrid.Inner n` lies in `Tri n`. -/
lemma add_u_mem_tri_of_inner {n : ℕ} {p : Vtx} (hp : p ∈ TriGrid.Inner n) (k : ZMod 6) :
    p + u k ∈ Tri n := by
  rcases p with ⟨x, y⟩
  simp only [TriGrid.Inner, Set.mem_ofPred_eq] at hp
  simp only [Tri, Set.mem_ofPred_eq]
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [u_zero, u_one, u_two, u_three, u_four, u_five] <;> omega

/-- Every rhombus incident to an interior vertex `p ∈ TriGrid.Inner n` lies in `Tri n`. -/
lemma rhombIn_of_inner {n : ℕ} {p : Vtx} (hp : p ∈ TriGrid.Inner n) (k : ZMod 6) :
    RhombIn n p k :=
  ⟨inner_subset_tri hp, add_u_mem_tri_of_inner hp k,
    add_u_mem_tri_of_inner hp (k + 1), add_u_mem_tri_of_inner hp (k - 1)⟩

/-- Symmetry equivalence for `RhombIn n` under reversing the diagonal `(p, k) ↦ (p + u k, k + 3)`. -/
lemma rhombIn_swap_iff (n : ℕ) (p : Vtx) (k : ZMod 6) :
    RhombIn n (p + u k) (k + 3) ↔ RhombIn n p k := by
  constructor
  · intro h
    have h' := h.swap
    have hk : (k + 3 : ZMod 6) + 3 = k := by
      rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [add_u_add_u_three, hk] at h'
    exact h'
  · exact RhombIn.swap

/-- Any height function `w : Vtx → ℤ`, shifted by `- w (0, 0)` and zeroed outside `Tri n`,
satisfies `HasBoundary` for its boundary first differences. -/
lemma hasBoundary_shift (n : ℕ) (w : Vtx → ℤ) :
    HasBoundary n
      (fun r => w (((r + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ)) - w ((r : ℤ), (r : ℤ)))
      (fun q => w (((q + 1 : ℕ) : ℤ), (n : ℤ)) - w ((q : ℤ), (n : ℤ)))
      (fun p => w ((0 : ℤ), ((p + 1 : ℕ) : ℤ)) - w ((0 : ℤ), (p : ℤ)))
      (fun v => if v ∈ Tri n then w v - w (0, 0) else 0) where
  off_tri := fun v hv => by simp [hv]
  left := fun i hi => by
    have hv : ((0 : ℤ), (i : ℤ)) ∈ Tri n := ⟨le_rfl, Nat.cast_nonneg _, by omega⟩
    simp only [hv, ite_true]
    have := Finset.sum_range_sub (fun p : ℕ => w ((0 : ℤ), (p : ℤ))) i
    simpa using this.symm
  diag := fun i hi => by
    have hv : ((i : ℤ), (i : ℤ)) ∈ Tri n := ⟨Nat.cast_nonneg _, le_rfl, by omega⟩
    simp only [hv, ite_true]
    have := Finset.sum_range_sub (fun r : ℕ => w ((r : ℤ), (r : ℤ))) i
    simpa using this.symm
  bottom := fun j hj => by
    have hv : ((j : ℤ), (n : ℤ)) ∈ Tri n := ⟨Nat.cast_nonneg _, by omega, le_rfl⟩
    simp only [hv, ite_true]
    have hL := Finset.sum_range_sub (fun p : ℕ => w ((0 : ℤ), (p : ℤ))) n
    have hB := Finset.sum_range_sub (fun q : ℕ => w ((q : ℤ), (n : ℤ))) j
    simp only [Nat.cast_zero] at hL hB
    linarith

/-! ### 1. Six-direction edge labels, triangle types, region edges, and gentle loops -/

/-- Six-direction undirected edge label of a puzzle `P` at vertex `p` along `u k`.
For `k ∈ {0, 1, 2}` this is `P.edge p k`; for `k ∈ {3, 4, 5}` it reads the opposite
direction from `p + u k`. -/
def Puzzle.edgeDir {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (p : Vtx) (k : ZMod 6) : PuzzleLabel :=
  match k with
  | (0 : ZMod 6) => P.edge p 0
  | (1 : ZMod 6) => P.edge p 1
  | (2 : ZMod 6) => P.edge p 2
  | (3 : ZMod 6) => P.edge (p + u 3) 0
  | (4 : ZMod 6) => P.edge (p + u 4) 1
  | (5 : ZMod 6) => P.edge (p + u 5) 2

/-- On canonical directions `dirZMod d`, `edgeDir` agrees with `P.edge`. -/
lemma Puzzle.edgeDir_dirZMod {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (p : Vtx) (d : Fin 3) :
    P.edgeDir p (dirZMod d) = P.edge p d := by
  match d with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-- Symmetry of `edgeDir` under reversing an edge `(p, k) ↦ (p + u k, k + 3)`. -/
theorem Puzzle.edgeDir_rev {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (p : Vtx) (k : ZMod 6) :
    P.edgeDir (p + u k) (k + 3) = P.edgeDir p k := by
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change P.edge (p + u 0 + u 3) 0 = P.edge p 0
    have h : p + u 0 + u 3 = p := by
      have hk : (0 : ZMod 6) + 3 = 3 := by decide
      rw [← hk]; exact add_u_add_u_three p 0
    rw [h]
  · change P.edge (p + u 1 + u 4) 1 = P.edge p 1
    have h : p + u 1 + u 4 = p := by
      have hk : (1 : ZMod 6) + 3 = 4 := by decide
      rw [← hk]; exact add_u_add_u_three p 1
    rw [h]
  · change P.edge (p + u 2 + u 5) 2 = P.edge p 2
    have h : p + u 2 + u 5 = p := by
      have hk : (2 : ZMod 6) + 3 = 5 := by decide
      rw [← hk]; exact add_u_add_u_three p 2
    rw [h]
  · rfl
  · rfl
  · rfl

/-- The six-direction lift of `w1`: `w1Dir k l` is the `pi1`-step along `u k` for label `l`. -/
def w1Dir (k : ZMod 6) (l : PuzzleLabel) : Vtx :=
  match k with
  | (0 : ZMod 6) => w1 0 l
  | (1 : ZMod 6) => w1 1 l
  | (2 : ZMod 6) => w1 2 l
  | (3 : ZMod 6) => -(w1 0 l)
  | (4 : ZMod 6) => -(w1 1 l)
  | (5 : ZMod 6) => -(w1 2 l)

/-- The six-direction lift of `w0`: `w0Dir k l = u k - w1Dir k l`. -/
def w0Dir (k : ZMod 6) (l : PuzzleLabel) : Vtx :=
  u k - w1Dir k l

/-- `pi1` step along any of the six directions `k : ZMod 6`. -/
theorem pi1_step_dir {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {p : Vtx} {k : ZMod 6} (hp : p ∈ Tri n) (hq : p + u k ∈ Tri n) :
    pi1 P (p + u k) = pi1 P p + w1Dir k (P.edgeDir p k) := by
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pi1_step P (d := 0) ⟨hp, hq⟩
  · exact pi1_step P (d := 1) ⟨hp, hq⟩
  · exact pi1_step P (d := 2) ⟨hp, hq⟩
  · have hpp : p + u 3 + u 0 = p := by
      have hk : (3 : ZMod 6) + 3 = 0 := by decide
      rw [← hk]; exact add_u_add_u_three p 3
    have hstep := pi1_step P (d := 0) ⟨hq, by simpa [dirZMod, hpp] using hp⟩
    simp only [dirZMod, hpp] at hstep
    simp only [w1Dir, Puzzle.edgeDir]
    rw [hstep]; abel
  · have hpp : p + u 4 + u 1 = p := by
      have hk : (4 : ZMod 6) + 3 = 1 := by decide
      rw [← hk]; exact add_u_add_u_three p 4
    have hstep := pi1_step P (d := 1) ⟨hq, by simpa [dirZMod, hpp] using hp⟩
    simp only [dirZMod, hpp] at hstep
    simp only [w1Dir, Puzzle.edgeDir]
    rw [hstep]; abel
  · have hpp : p + u 5 + u 2 = p := by
      have hk : (5 : ZMod 6) + 3 = 2 := by decide
      rw [← hk]; exact add_u_add_u_three p 5
    have hstep := pi1_step P (d := 2) ⟨hq, by simpa [dirZMod, hpp] using hp⟩
    simp only [dirZMod, hpp] at hstep
    simp only [w1Dir, Puzzle.edgeDir]
    rw [hstep]; abel

/-- `pi0` step along any of the six directions `k : ZMod 6`. -/
theorem pi0_step_dir {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {p : Vtx} {k : ZMod 6} (hp : p ∈ Tri n) (hq : p + u k ∈ Tri n) :
    pi0 P (p + u k) = pi0 P p + w0Dir k (P.edgeDir p k) := by
  have h1 := pi1_step_dir P hp hq
  simp only [pi0, hp, hq, ite_true, w0Dir, h1]
  abel

/-- Validity of the sector `k : ZMod 6` around a vertex `p` with radial edges `ea` (dir `k`),
`ec` (dir `k + 1`), and outer edge `ob` (connecting `p + u k` and `p + u (k + 1)`). -/
def ValidSector (k : ZMod 6) (ea ob ec : PuzzleLabel) : Prop :=
  match k with
  | (0 : ZMod 6) => ValidUp ea ob ec
  | (1 : ZMod 6) => ValidDown ec ob ea
  | (2 : ZMod 6) => ValidUp ec ea ob
  | (3 : ZMod 6) => ValidDown ob ea ec
  | (4 : ZMod 6) => ValidUp ob ec ea
  | (5 : ZMod 6) => ValidDown ea ec ob

instance (k : ZMod 6) (ea ob ec : PuzzleLabel) : Decidable (ValidSector k ea ob ec) := by
  match k with
  | (0 : ZMod 6) => exact inferInstanceAs (Decidable (ValidUp ea ob ec))
  | (1 : ZMod 6) => exact inferInstanceAs (Decidable (ValidDown ec ob ea))
  | (2 : ZMod 6) => exact inferInstanceAs (Decidable (ValidUp ec ea ob))
  | (3 : ZMod 6) => exact inferInstanceAs (Decidable (ValidDown ob ea ec))
  | (4 : ZMod 6) => exact inferInstanceAs (Decidable (ValidUp ob ec ea))
  | (5 : ZMod 6) => exact inferInstanceAs (Decidable (ValidDown ea ec ob))

/-- Outer edge label of sector `k` around `p` (the edge between `p + u k` and `p + u (k + 1)`). -/
def Puzzle.outerDir {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (p : Vtx) (k : ZMod 6) : PuzzleLabel :=
  P.edgeDir (p + u k) (k + 2)

/-- Every sector `k` around `p` whose three vertices lie in `Tri n` satisfies `ValidSector`. -/
theorem Puzzle.validSector {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {p : Vtx} {k : ZMod 6}
    (hp : p ∈ Tri n) (hk : p + u k ∈ Tri n) (hk1 : p + u (k + 1) ∈ Tri n) :
    ValidSector k (P.edgeDir p k) (P.outerDir p k) (P.edgeDir p (k + 1)) := by
  rcases p with ⟨x, y⟩
  simp only [Tri, Set.mem_ofPred_eq] at hp hk hk1
  have hx : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hp.1
  have hy : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg (hp.1.trans hp.2.1)
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · have h01 : (0 : ZMod 6) + 1 = 1 := by decide
    have h02 : (0 : ZMod 6) + 2 = 2 := by decide
    rw [h01] at hk1
    simp only [u_zero, u_one, Prod.mk_add_mk, add_zero] at hk hk1
    have h := P.valid_up x.toNat y.toNat (by omega) (by omega)
    have h1 : (x, y) + u 0 = (x, ((y.toNat + 1 : ℕ) : ℤ)) := by
      ext <;> (simp [u_zero]; try omega)
    change ValidUp (P.edge (x, y) 0) (P.edgeDir ((x, y) + u 0) (0 + 2)) (P.edgeDir (x, y) (0 + 1))
    rw [h01, h02, h1]
    change ValidUp (P.edge (x, y) 0) (P.edge (x, ((y.toNat + 1 : ℕ) : ℤ)) 2) (P.edge (x, y) 1)
    rw [hx, hy] at h; exact h
  · have h11 : (1 : ZMod 6) + 1 = 2 := by decide
    have h12 : (1 : ZMod 6) + 2 = 3 := by decide
    rw [h11] at hk1
    simp only [u_one, u_two, Prod.mk_add_mk, add_zero] at hk hk1
    have h := P.valid_down x.toNat y.toNat (by omega) (by omega)
    have h1 : (x, y) + u 1 + u 3 = (((x.toNat + 1 : ℕ) : ℤ), y) := by
      ext <;> (simp [u_one, u_three]; try omega)
    change ValidDown (P.edgeDir (x, y) (1 + 1)) (P.edgeDir ((x, y) + u 1) (1 + 2)) (P.edge (x, y) 1)
    rw [h11, h12]
    change ValidDown (P.edge (x, y) 2) (P.edge ((x, y) + u 1 + u 3) 0) (P.edge (x, y) 1)
    rw [h1]; rw [hx, hy] at h; exact h
  · have h21 : (2 : ZMod 6) + 1 = 3 := by decide
    have h22 : (2 : ZMod 6) + 2 = 4 := by decide
    rw [h21] at hk1
    simp only [u_two, u_three, Prod.mk_add_mk, add_zero] at hk hk1
    have h := P.valid_up x.toNat (y - 1).toNat (by omega) (by omega)
    have hy1 : (((y - 1).toNat : ℕ) : ℤ) = y - 1 := Int.toNat_of_nonneg (by omega)
    have hy2 : (((y - 1).toNat + 1 : ℕ) : ℤ) = y := by omega
    have h1 : (x, y) + u 3 = (x, y - 1) := by ext <;> simp [u_three]; ring
    have h2 : (x, y) + u 2 + u 4 = (x, y - 1) := by ext <;> (simp [u_two, u_four]; try ring)
    change ValidUp (P.edgeDir (x, y) (2 + 1)) (P.edge (x, y) 2) (P.edgeDir ((x, y) + u 2) (2 + 2))
    rw [h21, h22]
    change ValidUp (P.edge ((x, y) + u 3) 0) (P.edge (x, y) 2) (P.edge ((x, y) + u 2 + u 4) 1)
    rw [h1, h2]; rw [hx, hy1, hy2] at h; exact h
  · have h31 : (3 : ZMod 6) + 1 = 4 := by decide
    have h32 : (3 : ZMod 6) + 2 = 5 := by decide
    rw [h31] at hk1
    simp only [u_three, u_four, Prod.mk_add_mk, add_zero] at hk hk1
    have h := P.valid_down (x - 1).toNat (y - 1).toNat (by omega) (by omega)
    have hx1 : (((x - 1).toNat : ℕ) : ℤ) = x - 1 := Int.toNat_of_nonneg (by omega)
    have hx2 : (((x - 1).toNat + 1 : ℕ) : ℤ) = x := by omega
    have hy1 : (((y - 1).toNat : ℕ) : ℤ) = y - 1 := Int.toNat_of_nonneg (by omega)
    have h1 : (x, y) + u 3 = (x, y - 1) := by ext <;> simp [u_three]; ring
    have h2 : (x, y) + u 4 = (x - 1, y - 1) := by ext <;> simp [u_four] <;> ring
    have h3 : (x, y) + u 3 + u 5 = (x - 1, y - 1) := by ext <;> simp [u_three, u_five] <;> ring
    change ValidDown (P.edgeDir ((x, y) + u 3) (3 + 2)) (P.edge ((x, y) + u 3) 0)
      (P.edgeDir (x, y) (3 + 1))
    rw [h31, h32]
    change ValidDown (P.edge ((x, y) + u 3 + u 5) 2) (P.edge ((x, y) + u 3) 0)
      (P.edge ((x, y) + u 4) 1)
    rw [h3, h1, h2]; rw [hx1, hx2, hy1] at h; exact h
  · have h41 : (4 : ZMod 6) + 1 = 5 := by decide
    have h42 : (4 : ZMod 6) + 2 = 0 := by decide
    rw [h41] at hk1
    simp only [u_four, u_five, Prod.mk_add_mk, add_zero] at hk hk1
    have h := P.valid_up (x - 1).toNat (y - 1).toNat (by omega) (by omega)
    have hx1 : (((x - 1).toNat : ℕ) : ℤ) = x - 1 := Int.toNat_of_nonneg (by omega)
    have hy1 : (((y - 1).toNat : ℕ) : ℤ) = y - 1 := Int.toNat_of_nonneg (by omega)
    have hy2 : (((y - 1).toNat + 1 : ℕ) : ℤ) = y := by omega
    have h1 : (x, y) + u 4 = (x - 1, y - 1) := by ext <;> simp [u_four] <;> ring
    have h2 : (x, y) + u 5 = (x - 1, y) := by ext <;> simp [u_five]; ring
    change ValidUp (P.edgeDir ((x, y) + u 4) (4 + 2)) (P.edgeDir (x, y) (4 + 1))
      (P.edge ((x, y) + u 4) 1)
    rw [h41, h42]
    change ValidUp (P.edge ((x, y) + u 4) 0) (P.edge ((x, y) + u 5) 2) (P.edge ((x, y) + u 4) 1)
    rw [h1, h2]; rw [hx1, hy1, hy2] at h; exact h
  · have h51 : (5 : ZMod 6) + 1 = 0 := by decide
    have h52 : (5 : ZMod 6) + 2 = 1 := by decide
    rw [h51] at hk1
    simp only [u_five, u_zero, Prod.mk_add_mk, add_zero] at hk hk1
    have h := P.valid_down (x - 1).toNat y.toNat (by omega) (by omega)
    have hx1 : (((x - 1).toNat : ℕ) : ℤ) = x - 1 := Int.toNat_of_nonneg (by omega)
    have hx2 : (((x - 1).toNat + 1 : ℕ) : ℤ) = x := by omega
    have h1 : (x, y) + u 5 = (x - 1, y) := by ext <;> simp [u_five]; ring
    change ValidDown (P.edge ((x, y) + u 5) 2) (P.edgeDir (x, y) (5 + 1))
      (P.edgeDir ((x, y) + u 5) (5 + 2))
    rw [h51, h52]
    change ValidDown (P.edge ((x, y) + u 5) 2) (P.edge (x, y) 0) (P.edge ((x, y) + u 5) 1)
    rw [h1]; rw [hx1, hx2, hy] at h; exact h

/-- Type of a unit triangle in a KTW puzzle: monochromatic `0`, monochromatic `1`,
or a half-rhombus triangle (containing one `.zero`, one `.one`, and one `.ten` edge). -/
inductive TriType : Type
  | zeroTri
  | oneTri
  | rhombTri
  deriving DecidableEq, Repr

/-- Determine the `TriType` of a valid unit triangle from any two of its edge labels. -/
def triTypeOfPair (a b : PuzzleLabel) : TriType :=
  match a, b with
  | .zero, .zero => .zeroTri
  | .one, .one => .oneTri
  | _, _ => .rhombTri

/-- In any valid sector, `triTypeOfPair` on any two of its three edges gives the same type. -/
lemma triTypeOfPair_validSector {k : ZMod 6} {ea ob ec : PuzzleLabel}
    (h : ValidSector k ea ob ec) :
    triTypeOfPair ea ec = triTypeOfPair ea ob ∧
      triTypeOfPair ea ec = triTypeOfPair ob ec := by
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases ea <;> cases ob <;> cases ec <;>
    simp_all [ValidSector, ValidUp, ValidDown, triTypeOfPair]

/-- The `TriType` of sector `k` around `p` (the triangle `(p, p + u k, p + u (k + 1))`). -/
def Puzzle.triType {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (p : Vtx) (k : ZMod 6) : TriType :=
  triTypeOfPair (P.edgeDir p k) (P.edgeDir p (k + 1))

/-- Reversing the diagonal `(p, k)` to `(p + u k, k + 3)` swaps its left and right triangles:
sector `k` at `p` equals sector `k + 2` at `p + u k`. -/
theorem Puzzle.triType_rev_right {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {p : Vtx} {k : ZMod 6} (hr : RhombIn n p k) :
    P.triType (p + u k) (k + 2) = P.triType p k := by
  have hv := P.validSector hr.1 hr.2.1 hr.2.2.1
  have hpair := (triTypeOfPair_validSector hv).1
  have he1 : P.edgeDir (p + u k) (k + 3) = P.edgeDir p k := P.edgeDir_rev p k
  have hcomm : ∀ a b : PuzzleLabel, triTypeOfPair a b = triTypeOfPair b a := by
    intro a b; cases a <;> cases b <;> rfl
  have hk2 : (k + 2 : ZMod 6) + 1 = k + 3 := by ring
  rw [Puzzle.triType, hk2, he1, Puzzle.triType, hcomm, ← Puzzle.outerDir]
  exact hpair.symm

/-- Reversing `(p, k)` to `(p + u k, k + 3)` sends sector `k - 1` at `p` to sector `k + 3`
at `p + u k`. -/
theorem Puzzle.triType_rev_left {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {p : Vtx} {k : ZMod 6} (hr : RhombIn n p k) :
    P.triType (p + u k) (k + 3) = P.triType p (k - 1) := by
  have hr' : RhombIn n (p + u k) (k + 3) := hr.swap
  have h := P.triType_rev_right hr'
  have hk2 : (k + 3 : ZMod 6) + 2 = k - 1 := by
    rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [add_u_add_u_three, hk2] at h
  exact h.symm

/-- A directed edge `(p, k)` is an oriented region edge of `P` (KTW §4.1) when it is an
interior edge of `Tri n` separating two different piece types, oriented so that a `0`-region
lies on its right (`sector k`) or a `1`-region lies on its left (`sector k - 1`). -/
def Puzzle.IsRegEdge {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (p : Vtx) (k : ZMod 6) : Prop :=
  RhombIn n p k ∧ P.triType p (k - 1) ≠ P.triType p k ∧
    (P.triType p k = .zeroTri ∨ P.triType p (k - 1) = .oneTri)

instance {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K) (p : Vtx) (k : ZMod 6) :
    Decidable (P.IsRegEdge p k) := by
  unfold Puzzle.IsRegEdge RhombIn Tri
  infer_instance

/-- An interior edge separating two different triangle types is oriented in at least one
direction as a region edge. -/
lemma Puzzle.isRegEdge_or_rev {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {p : Vtx} {k : ZMod 6} (hr : RhombIn n p k)
    (hne : P.triType p (k - 1) ≠ P.triType p k) :
    P.IsRegEdge p k ∨ P.IsRegEdge (p + u k) (k + 3) := by
  have hr' : RhombIn n (p + u k) (k + 3) := hr.swap
  have hL : P.triType (p + u k) ((k + 3) - 1) = P.triType p k := by
    have : (k + 3 : ZMod 6) - 1 = k + 2 := by ring
    rw [this]; exact P.triType_rev_right hr
  have hR : P.triType (p + u k) (k + 3) = P.triType p (k - 1) := P.triType_rev_left hr
  cases h1 : P.triType p (k - 1) <;> cases h2 : P.triType p k
  · exact absurd (h1.trans h2.symm) hne
  · right; exact ⟨hr', by rw [hL, hR, h1, h2]; decide, Or.inl (by rw [hR, h1])⟩
  · right; exact ⟨hr', by rw [hL, hR, h1, h2]; decide, Or.inl (by rw [hR, h1])⟩
  · left; exact ⟨hr, hne, Or.inl h2⟩
  · exact absurd (h1.trans h2.symm) hne
  · left; exact ⟨hr, hne, Or.inr h1⟩
  · left; exact ⟨hr, hne, Or.inl h2⟩
  · right; exact ⟨hr', by rw [hL, hR, h1, h2]; decide, Or.inr (by rw [hL, h2])⟩
  · exact absurd (h1.trans h2.symm) hne

/-- A region edge and its reversal cannot both be oriented region edges. -/
lemma Puzzle.not_isRegEdge_rev {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {p : Vtx} {k : ZMod 6} (h : P.IsRegEdge p k) :
    ¬ P.IsRegEdge (p + u k) (k + 3) := by
  intro h'
  have hL : P.triType (p + u k) ((k + 3) - 1) = P.triType p k := by
    have : (k + 3 : ZMod 6) - 1 = k + 2 := by ring
    rw [this]; exact P.triType_rev_right h.1
  have hR : P.triType (p + u k) (k + 3) = P.triType p (k - 1) := P.triType_rev_left h.1
  rcases h with ⟨_, hne, hor⟩
  rcases h' with ⟨_, _, hor'⟩
  rw [hL, hR] at hor'
  rcases hor with h0 | h1 <;> rcases hor' with h0' | h1'
  · exact hne (h0'.trans h0.symm)
  · rw [h0] at h1'; cases h1'
  · rw [h1] at h0'; cases h0'
  · exact hne (h1.trans h1'.symm)

/-- The label of a region edge is not `.ten`. -/
lemma Puzzle.edgeDir_ne_ten_of_isRegEdge {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {p : Vtx} {k : ZMod 6} (h : P.IsRegEdge p k) :
    P.edgeDir p k ≠ .ten := by
  intro hten
  rcases h with ⟨_, _, h0 | h1⟩
  · simp [Puzzle.triType, hten, triTypeOfPair] at h0
  · simp [Puzzle.triType, hten, triTypeOfPair] at h1

/-- A gentle turn from direction `k` to direction `k'` turns by `0°` or `±60°`. -/
def IsGentleTurn (k k' : ZMod 6) : Prop :=
  k' = k ∨ k' = k + 1 ∨ k' = k + 5

instance (k k' : ZMod 6) : Decidable (IsGentleTurn k k') := by
  unfold IsGentleTurn; infer_instance

/-- One gentle step `(p, k) → (q, k')` between oriented region edges of `P` (KTW §4.1). -/
def Puzzle.GentleStep {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (e₁ e₂ : Vtx × ZMod 6) : Prop :=
  P.IsRegEdge e₁.1 e₁.2 ∧ P.IsRegEdge e₂.1 e₂.2 ∧
    e₂.1 = e₁.1 + u e₁.2 ∧ IsGentleTurn e₁.2 e₂.2

instance {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K) (e₁ e₂ : Vtx × ZMod 6) :
    Decidable (P.GentleStep e₁ e₂) := by
  unfold Puzzle.GentleStep; infer_instance

/-- `P` has a gentle loop (KTW §4.1) if there is a nonempty closed gentle path of directed
region edges. -/
def Puzzle.HasGentleLoop {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K) : Prop :=
  ∃ e : Vtx × ZMod 6, Relation.TransGen P.GentleStep e e

/-- A puzzle `P : Puzzle n I J K` is rigid (KTW §1.3, p. 4) if it is the unique puzzle with
boundary `(I, J, K)`. -/
def Puzzle.IsRigid {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K) : Prop :=
  ∀ Q : Puzzle n I J K, Q = P

/-- The finite set of all oriented region edges of `P`. -/
def Puzzle.regEdgeFinset {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K) :
    Finset (Vtx × ZMod 6) :=
  (triFinset n ×ˢ (Finset.univ : Finset (ZMod 6))).filter (fun e => P.IsRegEdge e.1 e.2)

/-- Membership in `regEdgeFinset` is the predicate `IsRegEdge`. -/
lemma Puzzle.mem_regEdgeFinset {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {e : Vtx × ZMod 6} :
    e ∈ P.regEdgeFinset ↔ P.IsRegEdge e.1 e.2 := by
  simp only [Puzzle.regEdgeFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true, mem_triFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

/-! ### 2. Local interior-vertex classification (the 29 valid configurations) -/

/-- A local 6-edge configuration `(e, o)` around an interior vertex is valid if all six
sectors satisfy `ValidSector`. -/
def LocalValid (e o : ZMod 6 → PuzzleLabel) : Prop :=
  ∀ k : ZMod 6, ValidSector k (e k) (o k) (e (k + 1))

instance (e o : ZMod 6 → PuzzleLabel) : Decidable (LocalValid e o) := by
  unfold LocalValid; infer_instance

/-- Local `TriType` of sector `k` for a 6-edge configuration `e`. -/
def localTriType (e : ZMod 6 → PuzzleLabel) (k : ZMod 6) : TriType :=
  triTypeOfPair (e k) (e (k + 1))

/-- Local outgoing region-edge predicate for a 6-edge configuration `e`. -/
def LocalOut (e : ZMod 6 → PuzzleLabel) (k : ZMod 6) : Prop :=
  localTriType e (k - 1) ≠ localTriType e k ∧
    (localTriType e k = .zeroTri ∨ localTriType e (k - 1) = .oneTri)

/-- Local incoming region-edge predicate for a 6-edge configuration `e`. -/
def LocalIn (e : ZMod 6 → PuzzleLabel) (k : ZMod 6) : Prop :=
  localTriType e (k - 1) ≠ localTriType e k ∧
    (localTriType e (k - 1) = .zeroTri ∨ localTriType e k = .oneTri)

instance (e : ZMod 6 → PuzzleLabel) (k : ZMod 6) : Decidable (LocalOut e k) := by
  unfold LocalOut; infer_instance

instance (e : ZMod 6 → PuzzleLabel) (k : ZMod 6) : Decidable (LocalIn e k) := by
  unfold LocalIn; infer_instance

/-- At any interior vertex `p ∈ TriGrid.Inner n`, every sector `k` lies in `Tri n`, so
`(P.edgeDir p, P.outerDir p)` satisfies `LocalValid`. -/
lemma Puzzle.localValid_of_inner {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {p : Vtx} (hp : p ∈ TriGrid.Inner n) :
    LocalValid (P.edgeDir p) (P.outerDir p) := fun k =>
  P.validSector (inner_subset_tri hp) (add_u_mem_tri_of_inner hp k)
    (add_u_mem_tri_of_inner hp (k + 1))

/-- At an interior vertex `p`, the direction `k` is locally outgoing if and only if `(p, k)` is an
oriented region edge. -/
lemma Puzzle.localOut_iff_isRegEdge {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {p : Vtx} (hp : p ∈ TriGrid.Inner n) (k : ZMod 6) :
    LocalOut (P.edgeDir p) k ↔ P.IsRegEdge p k := by
  have hr : RhombIn n p k := rhombIn_of_inner hp k
  simp [LocalOut, localTriType, Puzzle.IsRegEdge, Puzzle.triType, hr]

/-- At an interior vertex `p`, the direction `k` is locally incoming if and only if the reversed
edge `(p + u k, k + 3)`, which ends at `p`, is an oriented region edge. -/
lemma Puzzle.localIn_iff_isRegEdge_rev {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {p : Vtx} (hp : p ∈ TriGrid.Inner n) (k : ZMod 6) :
    LocalIn (P.edgeDir p) k ↔ P.IsRegEdge (p + u k) (k + 3) := by
  have hr : RhombIn n p k := rhombIn_of_inner hp k
  have hr' : RhombIn n (p + u k) (k + 3) := hr.swap
  have hL : P.triType (p + u k) ((k + 3) - 1) = P.triType p k := by
    have : (k + 3 : ZMod 6) - 1 = k + 2 := by ring
    rw [this]; exact P.triType_rev_right hr
  have hR : P.triType (p + u k) (k + 3) = P.triType p (k - 1) := P.triType_rev_left hr
  simp only [LocalIn, localTriType, Puzzle.IsRegEdge, hr', true_and, hL, hR]
  change (P.triType p (k - 1) ≠ P.triType p k ∧
      (P.triType p (k - 1) = .zeroTri ∨ P.triType p k = .oneTri)) ↔
    (P.triType p k ≠ P.triType p (k - 1) ∧
      (P.triType p (k - 1) = .zeroTri ∨ P.triType p k = .oneTri))
  exact ⟨fun ⟨hne, hor⟩ => ⟨hne.symm, hor⟩, fun ⟨hne, hor⟩ => ⟨hne.symm, hor⟩⟩

/-! ### 3. Rhombus count (KTW Proposition 4) and uniqueness from rhombi -/

/-- Determinant / signed area of two lattice vectors in `TriGrid`, oriented so that
`vtxDet (u 0) (u 2) = +1`. -/
def vtxDet (a b : Vtx) : ℤ := a.2 * b.1 - a.1 * b.2

/-- The `1`-contraction of an upward puzzle triangle has signed area one if all three labels are
`.one`, and zero otherwise. -/
lemma vtxDet_w1_validUp {eL eB eD : PuzzleLabel} (h : ValidUp eL eB eD) :
    vtxDet (w1 0 eL) (w1 2 eB) = if eL = .one ∧ eB = .one ∧ eD = .one then 1 else 0 := by
  revert h; cases eL <;> cases eB <;> cases eD <;> decide

/-- The `1`-contraction of a downward puzzle triangle has signed area one if all three labels are
`.one`, and zero otherwise. -/
lemma vtxDet_w1_validDown {eT eR eD : PuzzleLabel} (h : ValidDown eT eR eD) :
    vtxDet (w1 0 eR) (w1 2 eT) = if eT = .one ∧ eR = .one ∧ eD = .one then 1 else 0 := by
  revert h; cases eT <;> cases eR <;> cases eD <;> decide

/-- The `0`-contraction of an upward puzzle triangle has signed area one if all three labels are
`.zero`, and zero otherwise. -/
lemma vtxDet_w0_validUp {eL eB eD : PuzzleLabel} (h : ValidUp eL eB eD) :
    vtxDet (w0 0 eL) (w0 2 eB) = if eL = .zero ∧ eB = .zero ∧ eD = .zero then 1 else 0 := by
  revert h; cases eL <;> cases eB <;> cases eD <;> decide

/-- The `0`-contraction of a downward puzzle triangle has signed area one if all three labels are
`.zero`, and zero otherwise. -/
lemma vtxDet_w0_validDown {eT eR eD : PuzzleLabel} (h : ValidDown eT eR eD) :
    vtxDet (w0 0 eR) (w0 2 eT) = if eT = .zero ∧ eR = .zero ∧ eD = .zero then 1 else 0 := by
  revert h; cases eT <;> cases eR <;> cases eD <;> decide

/-- Discrete Green's area identity on `Tri n`: for any map `F : Vtx → Vtx`, the sum of
signed triangle areas over all `n²` unit triangles equals the boundary contour sum. -/
private theorem discrete_area_green (n : ℕ) (F : Vtx → Vtx) :
    (∑ i ∈ range n, ∑ j ∈ range (i + 1),
      vtxDet (F (j, (i : ℤ) + 1) - F (j, i))
        (F ((j : ℤ) + 1, (i : ℤ) + 1) - F (j, (i : ℤ) + 1))) +
    (∑ i ∈ range n, ∑ j ∈ range i,
      vtxDet (F ((j : ℤ) + 1, (i : ℤ) + 1) - F ((j : ℤ) + 1, i))
        (F ((j : ℤ) + 1, i) - F (j, i))) =
    (∑ i ∈ range n, vtxDet (F (0, i)) (F (0, (i : ℤ) + 1))) +
    (∑ j ∈ range n, vtxDet (F (j, n)) (F ((j : ℤ) + 1, n))) -
    (∑ i ∈ range n, vtxDet (F (i, i)) (F ((i : ℤ) + 1, (i : ℤ) + 1))) := by
  have hup : ∀ a b c : Vtx,
      vtxDet (b - a) (c - b) = vtxDet a b + vtxDet b c - vtxDet a c := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; simp [vtxDet]; ring
  have hdn : ∀ a b c : Vtx,
      vtxDet (c - b) (b - a) = vtxDet a c - vtxDet a b - vtxDet b c := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; simp [vtxDet]; ring
  induction n with
  | zero => simp
  | succ m ih =>
    have hrow :
        (∑ j ∈ range (m + 1),
          vtxDet (F (j, (m : ℤ) + 1) - F (j, m))
            (F ((j : ℤ) + 1, (m : ℤ) + 1) - F (j, (m : ℤ) + 1))) +
        (∑ j ∈ range m,
          vtxDet (F ((j : ℤ) + 1, (m : ℤ) + 1) - F ((j : ℤ) + 1, m))
            (F ((j : ℤ) + 1, m) - F (j, m))) =
        vtxDet (F (0, m)) (F (0, (m : ℤ) + 1)) +
        (∑ j ∈ range (m + 1), vtxDet (F (j, (m : ℤ) + 1)) (F ((j : ℤ) + 1, (m : ℤ) + 1))) -
        (∑ j ∈ range m, vtxDet (F (j, m)) (F ((j : ℤ) + 1, m))) -
        vtxDet (F (m, m)) (F ((m : ℤ) + 1, (m : ℤ) + 1)) := by
      have h1 :
          (∑ j ∈ range (m + 1),
            vtxDet (F (j, (m : ℤ) + 1) - F (j, m))
              (F ((j : ℤ) + 1, (m : ℤ) + 1) - F (j, (m : ℤ) + 1))) =
          (∑ j ∈ range (m + 1), vtxDet (F (j, m)) (F (j, (m : ℤ) + 1))) +
          (∑ j ∈ range (m + 1), vtxDet (F (j, (m : ℤ) + 1)) (F ((j : ℤ) + 1, (m : ℤ) + 1))) -
          (∑ j ∈ range (m + 1), vtxDet (F (j, m)) (F ((j : ℤ) + 1, (m : ℤ) + 1))) := by
        simp only [hup, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h2 :
          (∑ j ∈ range m,
            vtxDet (F ((j : ℤ) + 1, (m : ℤ) + 1) - F ((j : ℤ) + 1, m))
              (F ((j : ℤ) + 1, m) - F (j, m))) =
          (∑ j ∈ range m, vtxDet (F (j, m)) (F ((j : ℤ) + 1, (m : ℤ) + 1))) -
          (∑ j ∈ range m, vtxDet (F (j, m)) (F ((j : ℤ) + 1, m))) -
          (∑ j ∈ range m, vtxDet (F ((j : ℤ) + 1, m)) (F ((j : ℤ) + 1, (m : ℤ) + 1))) := by
        simp only [hdn, Finset.sum_sub_distrib]
      rw [h1, h2]
      have hshift :
          (∑ j ∈ range (m + 1), vtxDet (F (j, m)) (F (j, (m : ℤ) + 1))) =
          vtxDet (F (0, m)) (F (0, (m : ℤ) + 1)) +
          ∑ j ∈ range m, vtxDet (F ((j : ℤ) + 1, m)) (F ((j : ℤ) + 1, (m : ℤ) + 1)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]; ring
      have hdiag :
          (∑ j ∈ range (m + 1), vtxDet (F (j, m)) (F ((j : ℤ) + 1, (m : ℤ) + 1))) =
          (∑ j ∈ range m, vtxDet (F (j, m)) (F ((j : ℤ) + 1, (m : ℤ) + 1))) +
          vtxDet (F (m, m)) (F ((m : ℤ) + 1, (m : ℤ) + 1)) := by
        rw [Finset.sum_range_succ]
      rw [hshift, hdiag]; ring
    rw [Finset.sum_range_succ (fun i => ∑ j ∈ range (i + 1),
          vtxDet (F (j, (i : ℤ) + 1) - F (j, i))
            (F ((j : ℤ) + 1, (i : ℤ) + 1) - F (j, (i : ℤ) + 1))),
        Finset.sum_range_succ (fun i => ∑ j ∈ range i,
          vtxDet (F ((j : ℤ) + 1, (i : ℤ) + 1) - F ((j : ℤ) + 1, i))
            (F ((j : ℤ) + 1, i) - F (j, i))),
        Finset.sum_range_succ (fun i => vtxDet (F (0, i)) (F (0, (i : ℤ) + 1))),
        Finset.sum_range_succ (fun i => vtxDet (F (i, i)) (F ((i : ℤ) + 1, (i : ℤ) + 1)))]
    push_cast at ih hrow ⊢
    linarith

/-- Boundary contour sum of `vtxDet` for any map `F` taking `(0, i) ↦ (0, a_i)`,
`(i, i) ↦ (c_i, c_i)`, `(j, n) ↦ (b_j, k)` with `b_0 = 0, b_n = k`. -/
private lemma bdry_area_eval (n k : ℕ) (F : Vtx → Vtx)
    (hL : ∀ i ≤ n, (F (0, i)).1 = 0)
    (hD : ∀ i ≤ n, (F (i, i)).1 = (F (i, i)).2)
    (hB : ∀ j ≤ n, (F (j, n)).2 = k)
    (hB0 : (F (0, n)).1 = 0) (hBn : (F (n, n)).1 = k) :
    (∑ i ∈ range n, vtxDet (F (0, i)) (F (0, (i : ℤ) + 1))) +
    (∑ j ∈ range n, vtxDet (F (j, n)) (F ((j : ℤ) + 1, n))) -
    (∑ i ∈ range n, vtxDet (F (i, i)) (F ((i : ℤ) + 1, (i : ℤ) + 1))) = (k : ℤ) * k := by
  have h1 : (∑ i ∈ range n, vtxDet (F (0, i)) (F (0, (i : ℤ) + 1))) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have a := hL i (by omega)
    have b := hL (i + 1) (by omega); push_cast at b
    simp [vtxDet, a, b]
  have h3 : (∑ i ∈ range n, vtxDet (F (i, i)) (F ((i : ℤ) + 1, (i : ℤ) + 1))) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have a := hD i (by omega)
    have b := hD (i + 1) (by omega); push_cast at b
    simp [vtxDet, a, b]
  have h2 : (∑ j ∈ range n, vtxDet (F (j, n)) (F ((j : ℤ) + 1, n))) = (k : ℤ) * k := by
    have hterm : ∀ j ∈ range n,
        vtxDet (F (j, n)) (F ((j : ℤ) + 1, n)) =
          (k : ℤ) * ((F ((j : ℤ) + 1, n)).1 - (F (j, n)).1) := by
      intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      have a := hB j (by omega)
      have b := hB (j + 1) (by omega); push_cast at b
      simp [vtxDet, a, b]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have htel : (∑ j ∈ range n, ((F ((j : ℤ) + 1, n)).1 - (F (j, n)).1)) =
        (F (n, n)).1 - (F (0, n)).1 := by
      have := Finset.sum_range_sub (fun j : ℕ => (F (j, n)).1) n
      simpa using this
    rw [htel, hBn, hB0]
    simp only [sub_zero]
  rw [h1, h2, h3]; ring

private lemma validUp_tri_partition {eL eB eD : PuzzleLabel} (h : ValidUp eL eB eD) :
    ((if eL = .ten then (1 : ℤ) else 0) + (if eB = .ten then 1 else 0) +
      (if eD = .ten then 1 else 0)) +
    (if eL = .zero ∧ eB = .zero ∧ eD = .zero then 1 else 0) +
    (if eL = .one ∧ eB = .one ∧ eD = .one then 1 else 0) = 1 := by
  cases eL <;> cases eB <;> cases eD <;> simp_all [ValidUp]

private lemma validDown_tri_partition {eT eR eD : PuzzleLabel} (h : ValidDown eT eR eD) :
    ((if eT = .ten then (1 : ℤ) else 0) + (if eR = .ten then 1 else 0) +
      (if eD = .ten then 1 else 0)) +
    (if eT = .zero ∧ eR = .zero ∧ eD = .zero then 1 else 0) +
    (if eT = .one ∧ eR = .one ∧ eD = .one then 1 else 0) = 1 := by
  cases eT <;> cases eR <;> cases eD <;> simp_all [ValidDown]

private lemma sum_triFinset_eq_double_sum (n : ℕ) (f : Vtx → ℤ) :
    ∑ p ∈ triFinset n, f p =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1), f (j, i) := by
  have hsig : ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1), f (j, i) =
      ∑ x ∈ (range (n + 1)).sigma (fun i => range (i + 1)), f (x.2, x.1) := by
    rw [Finset.sum_sigma]
  rw [hsig]
  refine Finset.sum_nbij (fun p => (⟨p.2.toNat, p.1.toNat⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    rw [mem_triFinset, Tri, Set.mem_ofPred_eq] at hp
    simp only [Finset.mem_sigma, Finset.mem_range]; omega
  · intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 h
    rw [Finset.mem_coe, mem_triFinset, Tri, Set.mem_ofPred_eq] at hp1 hp2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; ext <;> omega
  · intro ⟨i, j⟩ hij
    rw [Finset.mem_coe, Finset.mem_sigma] at hij
    simp only [Finset.mem_range] at hij
    refine ⟨((j : ℤ), (i : ℤ)), ?_, by simp⟩
    rw [Finset.mem_coe, mem_triFinset, Tri, Set.mem_ofPred_eq]; omega
  · intro ⟨x, y⟩ hp
    rw [mem_triFinset, Tri, Set.mem_ofPred_eq] at hp
    have hx : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hp.1
    have hy : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg (hp.1.trans hp.2.1)
    simp [hx, hy]

/-- Each `.ten` edge of a puzzle is shared by exactly one upward and one downward triangle,
so summing the `.ten`-edge indicators over all unit triangles of `Tri n` gives `2 * P.rhombi.card`. -/
private lemma sum_ten_over_tris {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K) :
    (∑ i ∈ range n, ∑ j ∈ range (i + 1),
      ((if P.edge (j, i) 0 = .ten then (1 : ℤ) else 0) +
       (if P.edge (j, (i : ℤ) + 1) 2 = .ten then 1 else 0) +
       (if P.edge (j, i) 1 = .ten then 1 else 0))) +
    (∑ i ∈ range n, ∑ j ∈ range i,
      ((if P.edge (j, i) 2 = .ten then (1 : ℤ) else 0) +
       (if P.edge ((j : ℤ) + 1, i) 0 = .ten then 1 else 0) +
       (if P.edge (j, i) 1 = .ten then 1 else 0))) =
    2 * (P.rhombi.card : ℤ) := by
  have hcard : (P.rhombi.card : ℤ) =
      (∑ i ∈ range n, ∑ j ∈ range i, if P.edge ((j : ℤ) + 1, i) 0 = .ten then (1 : ℤ) else 0) +
      (∑ i ∈ range n, ∑ j ∈ range i, if P.edge (j, i) 1 = .ten then (1 : ℤ) else 0) +
      (∑ i ∈ range n, ∑ j ∈ range i, if P.edge (j, i) 2 = .ten then (1 : ℤ) else 0) := by
    have hsplit : P.rhombi.card =
        ((triFinset n).filter (fun p => P.edge p 0 = .ten)).card +
        ((triFinset n).filter (fun p => P.edge p 1 = .ten)).card +
        ((triFinset n).filter (fun p => P.edge p 2 = .ten)).card := by
      let S0 := ((triFinset n).filter (fun p => P.edge p 0 = .ten)).map
        ⟨fun p => (p, (0 : Fin 3)), fun _ _ h => (Prod.mk.inj h).1⟩
      let S1 := ((triFinset n).filter (fun p => P.edge p 1 = .ten)).map
        ⟨fun p => (p, (1 : Fin 3)), fun _ _ h => (Prod.mk.inj h).1⟩
      let S2 := ((triFinset n).filter (fun p => P.edge p 2 = .ten)).map
        ⟨fun p => (p, (2 : Fin 3)), fun _ _ h => (Prod.mk.inj h).1⟩
      have hsub : P.rhombi = (S0 ∪ S1) ∪ S2 := by
        ext ⟨p, d⟩
        simp only [S0, S1, S2, Puzzle.mem_rhombi, Finset.mem_union, Finset.mem_map,
          Finset.mem_filter, mem_triFinset]
        have h01 : (0 : Fin 3) ≠ 1 := by decide
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        match d with
        | ⟨0, _⟩ =>
          constructor
          · intro h; left; left; exact ⟨p, ⟨(P.rhombIn_of_ten h).1, h⟩, rfl⟩
          · rintro ((⟨a, ⟨_, ha⟩, hEq⟩ | ⟨a, _, hEq⟩) | ⟨a, _, hEq⟩)
            · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq; exact ha
            · exact absurd (Prod.mk.inj hEq).2.symm h01
            · exact absurd (Prod.mk.inj hEq).2.symm h02
        | ⟨1, _⟩ =>
          constructor
          · intro h; left; right; exact ⟨p, ⟨(P.rhombIn_of_ten h).1, h⟩, rfl⟩
          · rintro ((⟨a, _, hEq⟩ | ⟨a, ⟨_, ha⟩, hEq⟩) | ⟨a, _, hEq⟩)
            · exact absurd (Prod.mk.inj hEq).2 h01
            · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq; exact ha
            · exact absurd (Prod.mk.inj hEq).2.symm h12
        | ⟨2, _⟩ =>
          constructor
          · intro h; right; exact ⟨p, ⟨(P.rhombIn_of_ten h).1, h⟩, rfl⟩
          · rintro ((⟨a, _, hEq⟩ | ⟨a, _, hEq⟩) | ⟨a, ⟨_, ha⟩, hEq⟩)
            · exact absurd (Prod.mk.inj hEq).2 h02
            · exact absurd (Prod.mk.inj hEq).2 h12
            · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq; exact ha
      have hd01 : Disjoint S0 S1 := by
        have h01 : (0 : Fin 3) ≠ 1 := by decide
        rw [Finset.disjoint_left]; intro ⟨p, d⟩ h1 h2
        simp only [S0, S1, Finset.mem_map] at h1 h2
        obtain ⟨_, _, h1e⟩ := h1; obtain ⟨_, _, h2e⟩ := h2
        exact absurd ((Prod.mk.inj h1e).2.trans (Prod.mk.inj h2e).2.symm) h01
      have hd012 : Disjoint (S0 ∪ S1) S2 := by
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        rw [Finset.disjoint_left]; intro ⟨p, d⟩ h1 h2
        simp only [S0, S1, S2, Finset.mem_union, Finset.mem_map] at h1 h2
        obtain ⟨_, _, h2e⟩ := h2
        rcases h1 with ⟨_, _, h1e⟩ | ⟨_, _, h1e⟩
        · exact absurd ((Prod.mk.inj h1e).2.trans (Prod.mk.inj h2e).2.symm) h02
        · exact absurd ((Prod.mk.inj h1e).2.trans (Prod.mk.inj h2e).2.symm) h12
      rw [hsub, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
      simp [S0, S1, S2]
    rw [hsplit]; push_cast
    have hcast : ∀ (d : Fin 3) (x : Vtx),
        ((if P.edge x d = .ten then 1 else 0 : ℕ) : ℤ) = if P.edge x d = .ten then 1 else 0 :=
      fun _ _ => by split_ifs <;> rfl
    have h0 : (((triFinset n).filter (fun p => P.edge p 0 = .ten)).card : ℤ) =
        ∑ i ∈ range n, ∑ j ∈ range i, if P.edge ((j : ℤ) + 1, i) 0 = .ten then (1 : ℤ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp_rw [hcast 0]
      rw [sum_triFinset_eq_double_sum, Finset.sum_range_succ]
      have hlast : ∑ j ∈ range (n + 1), (if P.edge (j, n) 0 = .ten then (1 : ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        split_ifs with ht
        · have hr := P.rhombIn_of_ten ht; simp [dirZMod, rhombIn_zero_iff] at hr
        · rfl
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range_succ']
      have hzero : (if P.edge ((0 : ℕ), i) 0 = .ten then (1 : ℤ) else 0) = 0 := by
        split_ifs with ht
        · have hr := P.rhombIn_of_ten ht; simp [dirZMod, rhombIn_zero_iff] at hr
        · rfl
      rw [hzero, add_zero]; refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
    have h1 : (((triFinset n).filter (fun p => P.edge p 1 = .ten)).card : ℤ) =
        ∑ i ∈ range n, ∑ j ∈ range i, if P.edge (j, i) 1 = .ten then (1 : ℤ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp_rw [hcast 1]
      rw [sum_triFinset_eq_double_sum, Finset.sum_range_succ]
      have hlast : ∑ j ∈ range (n + 1), (if P.edge (j, n) 1 = .ten then (1 : ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        split_ifs with ht
        · have hr := P.rhombIn_of_ten ht; simp [dirZMod, rhombIn_one_iff] at hr
        · rfl
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range_succ]
      have hdiag : (if P.edge (i, i) 1 = .ten then (1 : ℤ) else 0) = 0 := by
        split_ifs with ht
        · have hr := P.rhombIn_of_ten ht; simp [dirZMod, rhombIn_one_iff] at hr
        · rfl
      rw [hdiag, add_zero]
    have h2 : (((triFinset n).filter (fun p => P.edge p 2 = .ten)).card : ℤ) =
        ∑ i ∈ range n, ∑ j ∈ range i, if P.edge (j, i) 2 = .ten then (1 : ℤ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp_rw [hcast 2]
      rw [sum_triFinset_eq_double_sum, Finset.sum_range_succ]
      have hlast : ∑ j ∈ range (n + 1), (if P.edge (j, n) 2 = .ten then (1 : ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        split_ifs with ht
        · have hr := P.rhombIn_of_ten ht; simp [dirZMod, rhombIn_two_iff] at hr
        · rfl
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range_succ]
      have hdiag : (if P.edge (i, i) 2 = .ten then (1 : ℤ) else 0) = 0 := by
        split_ifs with ht
        · have hr := P.rhombIn_of_ten ht; simp [dirZMod, rhombIn_two_iff] at hr
        · rfl
      rw [hdiag, add_zero]
    rw [h0, h1, h2]
  rw [hcard]
  have hL0 : (∑ i ∈ range n, ∑ j ∈ range (i + 1), if P.edge (j, i) 0 = .ten then (1 : ℤ) else 0) =
      ∑ i ∈ range n, ∑ j ∈ range i, if P.edge ((j : ℤ) + 1, i) 0 = .ten then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range_succ']
    have hz : (if P.edge ((0 : ℕ), i) 0 = .ten then (1 : ℤ) else 0) = 0 := by
      split_ifs with ht
      · have hr := P.rhombIn_of_ten ht; simp [dirZMod, rhombIn_zero_iff] at hr
      · rfl
    rw [hz, add_zero]; refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
  have hL1 : (∑ i ∈ range n, ∑ j ∈ range (i + 1), if P.edge (j, i) 1 = .ten then (1 : ℤ) else 0) =
      ∑ i ∈ range n, ∑ j ∈ range i, if P.edge (j, i) 1 = .ten then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range_succ]
    have hd : (if P.edge (i, i) 1 = .ten then (1 : ℤ) else 0) = 0 := by
      split_ifs with ht
      · have hr := P.rhombIn_of_ten ht; simp [dirZMod, rhombIn_one_iff] at hr
      · rfl
    rw [hd, add_zero]
  have hL2 : (∑ i ∈ range n, ∑ j ∈ range (i + 1),
      if P.edge (j, (i : ℤ) + 1) 2 = .ten then (1 : ℤ) else 0) =
      ∑ i ∈ range n, ∑ j ∈ range i, if P.edge (j, i) 2 = .ten then (1 : ℤ) else 0 := by
    cases n with
    | zero => simp
    | succ m =>
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ']
      have hlast : ∑ j ∈ range (m + 1),
          (if P.edge (j, ((m : ℕ) : ℤ) + 1) 2 = .ten then (1 : ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        split_ifs with ht
        · have hr := P.rhombIn_of_ten ht
          simp only [dirZMod, rhombIn_two_iff] at hr; omega
        · rfl
      rw [hlast, add_zero, Finset.range_zero, Finset.sum_empty, add_zero]
      refine Finset.sum_congr rfl fun i _ => by push_cast; rfl
  simp only [Finset.sum_add_distrib, hL0, hL1, hL2]
  ring

private lemma sum_tris_eq_sq (n : ℕ) :
    (∑ i ∈ range n, ((i : ℤ) + 1)) + (∑ i ∈ range n, (i : ℤ)) = (n : ℤ) * n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast at ih ⊢; linarith

/-- **KTW Proposition 4.** Every puzzle `P : Puzzle n I J K` with `#I = #J = #K = k`
has exactly `k * (n - k)` rhombus pieces (`P.rhombi.card = k * (n - k)`). -/
theorem Puzzle.card_rhombi {n k : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range n) (hJ : J ⊆ range n) (hK : K ⊆ range n)
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (P : Puzzle n I J K) :
    P.rhombi.card = k * (n - k) := by
  have hk_le : k ≤ n := by
    have := Finset.card_le_card hI; simp [hcI] at this; exact this
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  rw [Nat.add_sub_cancel_left]
  let n1 : ℤ :=
    (∑ i ∈ range (k + m), ∑ j ∈ range (i + 1),
      if P.edge (j, i) 0 = .one ∧ P.edge (j, (i : ℤ) + 1) 2 = .one ∧ P.edge (j, i) 1 = .one
      then (1 : ℤ) else 0) +
    (∑ i ∈ range (k + m), ∑ j ∈ range i,
      if P.edge (j, i) 2 = .one ∧ P.edge ((j : ℤ) + 1, i) 0 = .one ∧ P.edge (j, i) 1 = .one
      then (1 : ℤ) else 0)
  let n0 : ℤ :=
    (∑ i ∈ range (k + m), ∑ j ∈ range (i + 1),
      if P.edge (j, i) 0 = .zero ∧ P.edge (j, (i : ℤ) + 1) 2 = .zero ∧ P.edge (j, i) 1 = .zero
      then (1 : ℤ) else 0) +
    (∑ i ∈ range (k + m), ∑ j ∈ range i,
      if P.edge (j, i) 2 = .zero ∧ P.edge ((j : ℤ) + 1, i) 0 = .zero ∧ P.edge (j, i) 1 = .zero
      then (1 : ℤ) else 0)
  have hpi1_n1 : n1 = (k : ℤ) * k := by
    have hg := discrete_area_green (k + m) (pi1 P)
    have hbdry :
        (∑ i ∈ range (k + m), vtxDet (pi1 P (0, i)) (pi1 P (0, (i : ℤ) + 1))) +
        (∑ j ∈ range (k + m), vtxDet (pi1 P (j, ((k + m : ℕ) : ℤ)))
          (pi1 P ((j : ℤ) + 1, ((k + m : ℕ) : ℤ)))) -
        (∑ i ∈ range (k + m), vtxDet (pi1 P (i, i)) (pi1 P ((i : ℤ) + 1, (i : ℤ) + 1))) =
        (k : ℤ) * k := by
      apply bdry_area_eval (k + m) k (pi1 P)
      · intro i hi; rw [pi1_left_bdry P hi]
      · intro i hi; rw [pi1_diag_bdry P hi]
      · intro j hj; rw [pi1_bottom_bdry hJ hcJ P hj]
      · rw [pi1_left_bdry P le_rfl]
      · rw [pi1_diag_bdry P le_rfl]
        have hfk : (K.filter (· < k + m)) = K := by
          ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hx; exact Finset.mem_range.mp (hK hx)
        rw [hfk, hcK]
    rw [hbdry] at hg
    rw [← hg]; dsimp only [n1]; congr 1
    · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hi' : i < k + m := Finset.mem_range.mp hi
      have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hed0 : EdgeIn (k + m) ((j : ℤ), (i : ℤ)) 0 := by rw [edgeIn_zero_iff]; omega
      have hed2 : EdgeIn (k + m) ((j : ℤ), (i : ℤ) + 1) 2 := by rw [edgeIn_two_iff]; omega
      have hs0 := pi1_step P (d := 0) hed0
      have hs2 := pi1_step P (d := 2) hed2
      have h1 : pi1 P ((j : ℤ), (i : ℤ) + 1) - pi1 P ((j : ℤ), (i : ℤ)) =
          w1 0 (P.edge ((j : ℤ), (i : ℤ)) 0) := by
        have hsub : ((j : ℤ), (i : ℤ)) + u (dirZMod 0) = ((j : ℤ), (i : ℤ) + 1) := by
          ext <;> simp [dirZMod, u_zero]
        rw [hsub] at hs0; rw [hs0]; abel
      have h2 : pi1 P ((j : ℤ) + 1, (i : ℤ) + 1) - pi1 P ((j : ℤ), (i : ℤ) + 1) =
          w1 2 (P.edge ((j : ℤ), (i : ℤ) + 1) 2) := by
        have hsub : ((j : ℤ), (i : ℤ) + 1) + u (dirZMod 2) = ((j : ℤ) + 1, (i : ℤ) + 1) := by
          ext <;> simp [dirZMod, u_two]
        rw [hsub] at hs2; rw [hs2]; abel
      rw [h1, h2]
      have hvu := P.valid_up j i hj' hi'
      push_cast at hvu
      exact (vtxDet_w1_validUp hvu).symm
    · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hi' : i < k + m := Finset.mem_range.mp hi
      have hj' : j < i := Finset.mem_range.mp hj
      have hed2 : EdgeIn (k + m) ((j : ℤ), (i : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
      have hed0 : EdgeIn (k + m) ((j : ℤ) + 1, (i : ℤ)) 0 := by rw [edgeIn_zero_iff]; omega
      have hs2 := pi1_step P (d := 2) hed2
      have hs0 := pi1_step P (d := 0) hed0
      have h1 : pi1 P ((j : ℤ) + 1, (i : ℤ) + 1) - pi1 P ((j : ℤ) + 1, (i : ℤ)) =
          w1 0 (P.edge ((j : ℤ) + 1, (i : ℤ)) 0) := by
        have hsub : ((j : ℤ) + 1, (i : ℤ)) + u (dirZMod 0) = ((j : ℤ) + 1, (i : ℤ) + 1) := by
          ext <;> simp [dirZMod, u_zero]
        rw [hsub] at hs0; rw [hs0]; abel
      have h2 : pi1 P ((j : ℤ) + 1, (i : ℤ)) - pi1 P ((j : ℤ), (i : ℤ)) =
          w1 2 (P.edge ((j : ℤ), (i : ℤ)) 2) := by
        have hsub : ((j : ℤ), (i : ℤ)) + u (dirZMod 2) = ((j : ℤ) + 1, (i : ℤ)) := by
          ext <;> simp [dirZMod, u_two]
        rw [hsub] at hs2; rw [hs2]; abel
      rw [h1, h2]
      have hvd := P.valid_down j i hj' hi'
      push_cast at hvd
      exact (vtxDet_w1_validDown hvd).symm
  have hpi0_n0 : n0 = (m : ℤ) * m := by
    have hg := discrete_area_green (k + m) (pi0 P)
    have hbdry :
        (∑ i ∈ range (k + m), vtxDet (pi0 P (0, i)) (pi0 P (0, (i : ℤ) + 1))) +
        (∑ j ∈ range (k + m), vtxDet (pi0 P (j, ((k + m : ℕ) : ℤ)))
          (pi0 P ((j : ℤ) + 1, ((k + m : ℕ) : ℤ)))) -
        (∑ i ∈ range (k + m), vtxDet (pi0 P (i, i)) (pi0 P ((i : ℤ) + 1, (i : ℤ) + 1))) =
        (m : ℤ) * m := by
      apply bdry_area_eval (k + m) m (pi0 P)
      · intro i hi
        have hv : ((0 : ℤ), (i : ℤ)) ∈ Tri (k + m) := ⟨le_rfl, Nat.cast_nonneg _, by omega⟩
        simp [pi0, hv, pi1_left_bdry P hi]
      · intro i hi
        have hv : ((i : ℤ), (i : ℤ)) ∈ Tri (k + m) := ⟨Nat.cast_nonneg _, le_rfl, by omega⟩
        simp [pi0, hv, pi1_diag_bdry P hi]
      · intro j hj
        have hv : ((j : ℤ), ((k + m : ℕ) : ℤ)) ∈ Tri (k + m) :=
          ⟨Nat.cast_nonneg _, by omega, le_rfl⟩
        simp only [pi0, hv, ite_true, Prod.snd_sub, pi1_bottom_bdry hJ hcJ P hj]; omega
      · have hv : ((0 : ℤ), ((k + m : ℕ) : ℤ)) ∈ Tri (k + m) :=
          ⟨le_rfl, Nat.cast_nonneg _, le_rfl⟩
        simp only [pi0, hv, ite_true, pi1_left_bdry P le_rfl, Prod.fst_sub, sub_self]
      · have hv : (((k + m : ℕ) : ℤ), ((k + m : ℕ) : ℤ)) ∈ Tri (k + m) :=
          ⟨Nat.cast_nonneg _, le_rfl, le_rfl⟩
        have hfk : (K.filter (· < k + m)) = K := by
          ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hx; exact Finset.mem_range.mp (hK hx)
        simp only [pi0, hv, ite_true, Prod.fst_sub, pi1_diag_bdry P le_rfl, hfk, hcK]; omega
    rw [hbdry] at hg
    rw [← hg]; dsimp only [n0]; congr 1
    · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hi' : i < k + m := Finset.mem_range.mp hi
      have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hed0 : EdgeIn (k + m) ((j : ℤ), (i : ℤ)) 0 := by rw [edgeIn_zero_iff]; omega
      have hed2 : EdgeIn (k + m) ((j : ℤ), (i : ℤ) + 1) 2 := by rw [edgeIn_two_iff]; omega
      have hs0 := pi0_step P (d := 0) hed0
      have hs2 := pi0_step P (d := 2) hed2
      have h1 : pi0 P ((j : ℤ), (i : ℤ) + 1) - pi0 P ((j : ℤ), (i : ℤ)) =
          w0 0 (P.edge ((j : ℤ), (i : ℤ)) 0) := by
        have hsub : ((j : ℤ), (i : ℤ)) + u (dirZMod 0) = ((j : ℤ), (i : ℤ) + 1) := by
          ext <;> simp [dirZMod, u_zero]
        rw [hsub] at hs0; rw [hs0]; abel
      have h2 : pi0 P ((j : ℤ) + 1, (i : ℤ) + 1) - pi0 P ((j : ℤ), (i : ℤ) + 1) =
          w0 2 (P.edge ((j : ℤ), (i : ℤ) + 1) 2) := by
        have hsub : ((j : ℤ), (i : ℤ) + 1) + u (dirZMod 2) = ((j : ℤ) + 1, (i : ℤ) + 1) := by
          ext <;> simp [dirZMod, u_two]
        rw [hsub] at hs2; rw [hs2]; abel
      rw [h1, h2]
      have hvu := P.valid_up j i hj' hi'
      push_cast at hvu
      exact (vtxDet_w0_validUp hvu).symm
    · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hi' : i < k + m := Finset.mem_range.mp hi
      have hj' : j < i := Finset.mem_range.mp hj
      have hed2 : EdgeIn (k + m) ((j : ℤ), (i : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
      have hed0 : EdgeIn (k + m) ((j : ℤ) + 1, (i : ℤ)) 0 := by rw [edgeIn_zero_iff]; omega
      have hs2 := pi0_step P (d := 2) hed2
      have hs0 := pi0_step P (d := 0) hed0
      have h1 : pi0 P ((j : ℤ) + 1, (i : ℤ) + 1) - pi0 P ((j : ℤ) + 1, (i : ℤ)) =
          w0 0 (P.edge ((j : ℤ) + 1, (i : ℤ)) 0) := by
        have hsub : ((j : ℤ) + 1, (i : ℤ)) + u (dirZMod 0) = ((j : ℤ) + 1, (i : ℤ) + 1) := by
          ext <;> simp [dirZMod, u_zero]
        rw [hsub] at hs0; rw [hs0]; abel
      have h2 : pi0 P ((j : ℤ) + 1, (i : ℤ)) - pi0 P ((j : ℤ), (i : ℤ)) =
          w0 2 (P.edge ((j : ℤ), (i : ℤ)) 2) := by
        have hsub : ((j : ℤ), (i : ℤ)) + u (dirZMod 2) = ((j : ℤ) + 1, (i : ℤ)) := by
          ext <;> simp [dirZMod, u_two]
        rw [hsub] at hs2; rw [hs2]; abel
      rw [h1, h2]
      have hvd := P.valid_down j i hj' hi'
      push_cast at hvd
      exact (vtxDet_w0_validDown hvd).symm
  have htot : 2 * (P.rhombi.card : ℤ) + n0 + n1 = ((k + m : ℕ) : ℤ) * (k + m : ℕ) := by
    rw [← sum_ten_over_tris P]
    dsimp only [n0, n1]
    have hup_sum :
        (∑ i ∈ range (k + m), ∑ j ∈ range (i + 1),
          ((if P.edge (j, i) 0 = .ten then (1 : ℤ) else 0) +
           (if P.edge (j, (i : ℤ) + 1) 2 = .ten then 1 else 0) +
           (if P.edge (j, i) 1 = .ten then 1 else 0))) +
        (∑ i ∈ range (k + m), ∑ j ∈ range (i + 1),
          if P.edge (j, i) 0 = .zero ∧ P.edge (j, (i : ℤ) + 1) 2 = .zero ∧ P.edge (j, i) 1 = .zero
          then (1 : ℤ) else 0) +
        (∑ i ∈ range (k + m), ∑ j ∈ range (i + 1),
          if P.edge (j, i) 0 = .one ∧ P.edge (j, (i : ℤ) + 1) 2 = .one ∧ P.edge (j, i) 1 = .one
          then (1 : ℤ) else 0) =
        ∑ i ∈ range (k + m), ((i : ℤ) + 1) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < k + m := Finset.mem_range.mp hi
      trans (∑ j ∈ range (i + 1), (1 : ℤ))
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hvu := P.valid_up j i hj' hi'
        push_cast at hvu
        exact validUp_tri_partition hvu
      · simp
    have hdn_sum :
        (∑ i ∈ range (k + m), ∑ j ∈ range i,
          ((if P.edge (j, i) 2 = .ten then (1 : ℤ) else 0) +
           (if P.edge ((j : ℤ) + 1, i) 0 = .ten then 1 else 0) +
           (if P.edge (j, i) 1 = .ten then 1 else 0))) +
        (∑ i ∈ range (k + m), ∑ j ∈ range i,
          if P.edge (j, i) 2 = .zero ∧ P.edge ((j : ℤ) + 1, i) 0 = .zero ∧ P.edge (j, i) 1 = .zero
          then (1 : ℤ) else 0) +
        (∑ i ∈ range (k + m), ∑ j ∈ range i,
          if P.edge (j, i) 2 = .one ∧ P.edge ((j : ℤ) + 1, i) 0 = .one ∧ P.edge (j, i) 1 = .one
          then (1 : ℤ) else 0) =
        ∑ i ∈ range (k + m), (i : ℤ) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < k + m := Finset.mem_range.mp hi
      trans (∑ j ∈ range i, (1 : ℤ))
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < i := Finset.mem_range.mp hj
        have hvd := P.valid_down j i hj' hi'
        push_cast at hvd
        exact validDown_tri_partition hvd
      · simp
    have hnsq := sum_tris_eq_sq (k + m)
    linarith
  rw [hpi1_n1, hpi0_n0] at htot
  push_cast at htot
  have hres : (P.rhombi.card : ℤ) = (k : ℤ) * m := by linarith
  have : (P.rhombi.card : ℤ) = ((k * m : ℕ) : ℤ) := by rw [hres, Nat.cast_mul]
  exact Int.ofNat.inj this

private lemma validUp_eq_of_left_and_ten : ∀ (a1 b1 c1 a2 b2 c2 : PuzzleLabel),
    ValidUp a1 b1 c1 → ValidUp a2 b2 c2 →
    a1 = a2 → ((b1 = .ten) ↔ (b2 = .ten)) → ((c1 = .ten) ↔ (c2 = .ten)) →
    b1 = b2 ∧ c1 = c2 := by
  decide

private lemma validDown_eq_of_diag_and_ten : ∀ (a1 b1 c1 a2 b2 c2 : PuzzleLabel),
    ValidDown a1 b1 c1 → ValidDown a2 b2 c2 →
    c1 = c2 → ((a1 = .ten) ↔ (a2 = .ten)) → ((b1 = .ten) ↔ (b2 = .ten)) →
    a1 = a2 ∧ b1 = b2 := by
  decide

/-- A puzzle is uniquely determined by its boundary `(I, J, K)` and its set of `.ten` edges
(`P.rhombi`). -/
theorem Puzzle.eq_of_rhombi_eq {n : ℕ} {I J K : Finset ℕ}
    {P Q : Puzzle n I J K} (hR : P.rhombi = Q.rhombi) : P = Q := by
  have hten : ∀ p d, P.edge p d = .ten ↔ Q.edge p d = .ten := by
    intro p d; rw [← P.mem_rhombi, ← Q.mem_rhombi, hR]
  have hrow : ∀ i : ℕ, i < n → ∀ j : ℕ, j ≤ i →
      P.edge (j, i) 0 = Q.edge (j, i) 0 ∧
      P.edge (j, i) 1 = Q.edge (j, i) 1 ∧
      P.edge (j, ((i + 1 : ℕ) : ℤ)) 2 = Q.edge (j, ((i + 1 : ℕ) : ℤ)) 2 := by
    intro i hi j
    induction j with
    | zero =>
      intro _
      have h0 : P.edge ((0 : ℕ), i) 0 = Q.edge ((0 : ℕ), i) 0 := by
        simpa using (P.left_bdry i hi).trans (Q.left_bdry i hi).symm
      have hup := validUp_eq_of_left_and_ten _ _ _ _ _ _
        (P.valid_up 0 i (Nat.zero_le i) hi) (Q.valid_up 0 i (Nat.zero_le i) hi)
        (by simpa using h0) (hten _ 2) (hten _ 1)
      exact ⟨h0, by simpa using hup.2, by simpa using hup.1⟩
    | succ j ih =>
      intro hj
      have ⟨_, h1prev, _⟩ := ih (by omega)
      have hdn := validDown_eq_of_diag_and_ten _ _ _ _ _ _
        (P.valid_down j i (by omega) hi) (Q.valid_down j i (by omega) hi)
        h1prev (hten _ 2) (hten _ 0)
      have h0 : P.edge ((j + 1 : ℕ), i) 0 = Q.edge ((j + 1 : ℕ), i) 0 := hdn.2
      have hup := validUp_eq_of_left_and_ten _ _ _ _ _ _
        (P.valid_up (j + 1) i hj hi) (Q.valid_up (j + 1) i hj hi)
        h0 (hten _ 2) (hten _ 1)
      exact ⟨h0, hup.2, hup.1⟩
  ext ⟨x, y⟩ d
  by_cases he : EdgeIn n (x, y) d
  · match d with
    | ⟨0, _⟩ =>
      have he0 : EdgeIn n (x, y) 0 := he
      rw [edgeIn_zero_iff] at he0
      have hx : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg (by omega)
      have hy : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg (by omega)
      simpa [hx, hy] using (hrow y.toNat (by omega) x.toNat (by omega)).1
    | ⟨1, _⟩ =>
      have he1 : EdgeIn n (x, y) 1 := he
      rw [edgeIn_one_iff] at he1
      have hx : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg (by omega)
      have hy : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg (by omega)
      simpa [hx, hy] using (hrow y.toNat (by omega) x.toNat (by omega)).2.1
    | ⟨2, _⟩ =>
      have he2 : EdgeIn n (x, y) 2 := he
      rw [edgeIn_two_iff] at he2
      have hx : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg (by omega)
      have hy : (((y - 1).toNat + 1 : ℕ) : ℤ) = y := by omega
      have h := (hrow (y - 1).toNat (by omega) x.toNat (by omega)).2.2
      rw [hx, hy] at h; exact h
  · rw [P.off_tri (x, y) d he, Q.off_tri (x, y) d he]

/-! ### 4. Slack integration on `TriGrid` and KTW Theorem 6 (`rigid_of_no_gentle_loop`) -/

/-- General `TriGrid` slack integration: any symmetric integer function `s : Vtx → ZMod 6 → ℤ`
on the rhombi of `Tri n` satisfying the hexagon identity at every interior vertex integrates
to a height function `w : Vtx → ℤ` with `slack w p k = s p k` for every `RhombIn n p k`. -/
theorem exists_height_of_hexagon (n : ℕ) (s : Vtx → ZMod 6 → ℤ)
    (hsym : ∀ p k, RhombIn n p k → s (p + u k) (k + 3) = s p k)
    (hhex : ∀ p, p ∈ TriGrid.Inner n → ∀ k : ZMod 6,
      s p k + s p (k + 1) = s p (k + 3) + s p (k + 4)) :
    ∃ w : Vtx → ℤ, ∀ p k, RhombIn n p k → slack w p k = s p k := by
  let diagA : ℕ → ℤ := fun i => -(∑ t ∈ range i, s ((t : ℤ) + 1, (t : ℤ) + 1) 0)
  let a : ℕ → ℕ → ℤ := fun p q =>
    if q < p then s (q, p) 1
    else if q = p then diagA p
    else 0
  let nu : ℕ → ℤ := fun i => -(∑ t ∈ range i, (a (t + 1) 0 + s (0, (t : ℤ) + 1) 2))
  let w : Vtx → ℤ := fun v =>
    if 0 ≤ v.1 ∧ 0 ≤ v.2 then
      (∑ p ∈ range v.2.toNat, nu p) + ∑ p ∈ range v.2.toNat, ∑ q ∈ range v.1.toNat, a p q
    else 0
  refine ⟨w, fun p k hr => ?_⟩
  have hw_eval : ∀ j i : ℕ,
      w (j, i) = (∑ p ∈ range i, nu p) + ∑ p ∈ range i, ∑ q ∈ range j, a p q := by
    intro j i; simp [w]
  have hslack1 : ∀ j i : ℕ, j < i → i < n → slack w (j, i) 1 = s (j, i) 1 := by
    intro j i hji hin
    rw [slack_one_apply]
    have h1 : ((j : ℤ) + 1, (i : ℤ) + 1) = (((j + 1 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ)) := by
      push_cast; rfl
    have h2 : ((j : ℤ) + 1, (i : ℤ)) = (((j + 1 : ℕ) : ℤ), (i : ℤ)) := by push_cast; rfl
    have h3 : ((j : ℤ), (i : ℤ) + 1) = ((j : ℤ), ((i + 1 : ℕ) : ℤ)) := by push_cast; rfl
    rw [h1, h2, h3, hw_eval, hw_eval, hw_eval, hw_eval]
    simp only [Finset.sum_range_succ]
    have ha : a i j = s (j, i) 1 := by simp [a, hji]
    linarith
  have hslack0 : ∀ j i : ℕ, 1 ≤ j → j ≤ i → i < n → slack w (j, i) 0 = s (j, i) 0 := by
    intro j i hj hji hin
    obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      rw [slack_zero_apply]
      have h1 : ((j : ℤ), (j : ℤ) + 1) = ((j : ℤ), ((j + 1 : ℕ) : ℤ)) := by push_cast; rfl
      have h2 : ((j : ℤ) + 1, (j : ℤ) + 1) = (((j + 1 : ℕ) : ℤ), ((j + 1 : ℕ) : ℤ)) := by
        push_cast; rfl
      have h3 : ((j : ℤ) - 1, (j : ℤ)) = (((j - 1 : ℕ) : ℤ), (j : ℤ)) := by
        ext <;> simp [Nat.cast_sub hj]
      rw [h1, h2, h3, hw_eval, hw_eval, hw_eval, hw_eval]
      have hsplit : ∑ p ∈ range j, ∑ q ∈ range j, a p q =
          (∑ p ∈ range j, ∑ q ∈ range (j - 1), a p q) + ∑ p ∈ range j, a p (j - 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hj1 : j = (j - 1) + 1 := by omega
        conv_lhs => rw [hj1, Finset.sum_range_succ]
      have hsum1 : ∑ p ∈ range j, a p (j - 1) = diagA (j - 1) := by
        have hj1 : j = (j - 1) + 1 := by omega
        have hstep : ∑ p ∈ range j, a p (j - 1) =
            (∑ p ∈ range (j - 1), a p (j - 1)) + a (j - 1) (j - 1) := by
          conv_lhs => rw [hj1]
          exact Finset.sum_range_succ (fun p => a p (j - 1)) (j - 1)
        have hz : ∑ p ∈ range (j - 1), a p (j - 1) = 0 := by
          apply Finset.sum_eq_zero; intro p hp
          have hp' : p < j - 1 := Finset.mem_range.mp hp
          simp only [a]; split_ifs <;> omega
        rw [hstep, hz, zero_add]; simp [a]
      have hsum2 : ∑ p ∈ range (j + 1), a p j = diagA j := by
        rw [Finset.sum_range_succ]
        have hz : ∑ p ∈ range j, a p j = 0 := by
          apply Finset.sum_eq_zero; intro p hp
          have hp' : p < j := Finset.mem_range.mp hp
          simp only [a]; split_ifs <;> omega
        rw [hz, zero_add]; simp [a]
      have hdiag_diff : diagA (j - 1) - diagA j = s (j, j) 0 := by
        have hj1 : j = (j - 1) + 1 := by omega
        have hstep : ∑ t ∈ range j, s ((t : ℤ) + 1, (t : ℤ) + 1) 0 =
            (∑ t ∈ range (j - 1), s ((t : ℤ) + 1, (t : ℤ) + 1) 0) +
            s ((((j - 1 : ℕ) : ℤ) + 1), (((j - 1 : ℕ) : ℤ) + 1)) 0 := by
          conv_lhs => rw [hj1, Finset.sum_range_succ]
        have hcast : (((j - 1 : ℕ) : ℤ) + 1) = (j : ℤ) := by omega
        rw [hcast] at hstep
        dsimp only [diagA]; linarith
      have hsum3 : ∑ p ∈ range (j + 1), ∑ q ∈ range (j + 1), a p q =
          (∑ p ∈ range (j + 1), ∑ q ∈ range j, a p q) + ∑ p ∈ range (j + 1), a p j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_range_succ _ _
      rw [hsum3, hsplit, hsum1, hsum2]
      linarith
    | succ d ih =>
      have hp_in : ((j : ℤ), ((j + d + 1 : ℕ) : ℤ)) ∈ TriGrid.Inner n := by
        simp only [TriGrid.Inner, Set.mem_ofPred_eq]; omega
      have hw_hex := slack_add_slack_hexagon w ((j : ℤ), ((j + d + 1 : ℕ) : ℤ)) 0
      have hs_hex := hhex ((j : ℤ), ((j + d + 1 : ℕ) : ℤ)) hp_in 0
      have heq3 : ((j : ℤ), ((j + d + 1 : ℕ) : ℤ)) + u 3 = ((j : ℤ), ((j + d : ℕ) : ℤ)) := by
        ext <;> simp [u_three]
      have heq4 : ((j : ℤ), ((j + d + 1 : ℕ) : ℤ)) + u 4 =
          (((j - 1 : ℕ) : ℤ), ((j + d : ℕ) : ℤ)) := by
        ext <;> (simp [u_four]; try omega)
      have hr3 : RhombIn n ((j : ℤ), ((j + d + 1 : ℕ) : ℤ)) 3 := by
        rw [← rhombIn_swap_iff, heq3]
        have : (3 : ZMod 6) + 3 = 0 := by decide
        rw [this, rhombIn_zero_iff]; omega
      have hr4 : RhombIn n ((j : ℤ), ((j + d + 1 : ℕ) : ℤ)) 4 := by
        rw [← rhombIn_swap_iff, heq4]
        have : (4 : ZMod 6) + 3 = 1 := by decide
        rw [this, rhombIn_one_iff]; omega
      have hs3 : s ((j : ℤ), ((j + d + 1 : ℕ) : ℤ)) 3 = s ((j : ℤ), ((j + d : ℕ) : ℤ)) 0 := by
        have := hsym _ _ hr3; rw [heq3] at this
        have hk : (3 : ZMod 6) + 3 = 0 := by decide
        rw [hk] at this; exact this.symm
      have hs4 : s ((j : ℤ), ((j + d + 1 : ℕ) : ℤ)) 4 =
          s (((j - 1 : ℕ) : ℤ), ((j + d : ℕ) : ℤ)) 1 := by
        have := hsym _ _ hr4; rw [heq4] at this
        have hk : (4 : ZMod 6) + 3 = 1 := by decide
        rw [hk] at this; exact this.symm
      have hw3 : slack w ((j : ℤ), ((j + d + 1 : ℕ) : ℤ)) 3 =
          slack w ((j : ℤ), ((j + d : ℕ) : ℤ)) 0 := by
        rw [← slack_swap w _ 3, heq3]; rfl
      have hw4 : slack w ((j : ℤ), ((j + d + 1 : ℕ) : ℤ)) 4 =
          slack w (((j - 1 : ℕ) : ℤ), ((j + d : ℕ) : ℤ)) 1 := by
        rw [← slack_swap w _ 4, heq4]; rfl
      have h0_prev := ih (by omega) (by omega)
      have h1_cur := hslack1 j (j + d + 1) (by omega) (by omega)
      have h1_prev := hslack1 (j - 1) (j + d) (by omega) (by omega)
      have hk01 : (0 : ZMod 6) + 1 = 1 := by decide
      have hk03 : (0 : ZMod 6) + 3 = 3 := by decide
      have hk04 : (0 : ZMod 6) + 4 = 4 := by decide
      rw [hk01, hk03, hk04, hw3, hw4] at hw_hex
      rw [hk01, hk03, hk04, hs3, hs4] at hs_hex
      have : j + (d + 1) = j + d + 1 := by omega
      rw [this]; linarith
  have hslack2 : ∀ j i : ℕ, j < i → i < n → slack w (j, i) 2 = s (j, i) 2 := by
    intro j i hji hin
    induction j with
    | zero =>
      rw [slack_two_apply]
      have h0 : ((0 : ℤ), (i : ℤ)) = (((0 : ℕ) : ℤ), (i : ℤ)) := rfl
      have h1 : ((0 : ℤ) + 1, (i : ℤ)) = (((1 : ℕ) : ℤ), (i : ℤ)) := by norm_num
      have h2 : ((0 : ℤ) + 1, (i : ℤ) + 1) = (((1 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ)) := by
        push_cast; rfl
      have h3 : ((0 : ℤ), (i : ℤ) - 1) = (((0 : ℕ) : ℤ), ((i - 1 : ℕ) : ℤ)) := by
        ext <;> simp [Nat.cast_sub (show 1 ≤ i by omega)]
      simp only [Nat.cast_zero]
      rw [h1, h2, h3, show w (0, (i : ℤ)) = w (((0 : ℕ) : ℤ), (i : ℤ)) from rfl,
        hw_eval 0 i, hw_eval 1 i, hw_eval 1 (i + 1), hw_eval 0 (i - 1)]
      have hi1 : i = (i - 1) + 1 := by omega
      have hnu_diff : nu (i - 1) - nu i = a i 0 + s (0, i) 2 := by
        have hstep : ∑ t ∈ range i, (a (t + 1) 0 + s (0, (t : ℤ) + 1) 2) =
            (∑ t ∈ range (i - 1), (a (t + 1) 0 + s (0, (t : ℤ) + 1) 2)) +
            (a ((i - 1) + 1) 0 + s (0, (((i - 1 : ℕ) : ℤ) + 1)) 2) := by
          conv_lhs => rw [hi1, Finset.sum_range_succ]
        have hc : (((i - 1 : ℕ) : ℤ) + 1) = (i : ℤ) := by omega
        have hi2 : (i - 1) + 1 = i := by omega
        rw [hc, hi2] at hstep
        dsimp only [nu]; linarith
      have hsum_nu : ∑ p ∈ range i, nu p = (∑ p ∈ range (i - 1), nu p) + nu (i - 1) := by
        conv_lhs => rw [hi1, Finset.sum_range_succ]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero,
        zero_add]
      rw [hsum_nu]; linarith
    | succ j ih =>
      have hp_in : (((j + 1 : ℕ) : ℤ), (i : ℤ)) ∈ TriGrid.Inner n := by
        simp only [TriGrid.Inner, Set.mem_ofPred_eq]; omega
      have hw_hex := slack_add_slack_hexagon w (((j + 1 : ℕ) : ℤ), (i : ℤ)) 1
      have hs_hex := hhex (((j + 1 : ℕ) : ℤ), (i : ℤ)) hp_in 1
      have heq4 : (((j + 1 : ℕ) : ℤ), (i : ℤ)) + u 4 = ((j : ℤ), ((i - 1 : ℕ) : ℤ)) := by
        ext <;> (simp [u_four]; try omega)
      have heq5 : (((j + 1 : ℕ) : ℤ), (i : ℤ)) + u 5 = ((j : ℤ), (i : ℤ)) := by
        ext <;> simp [u_five]
      have hr4 : RhombIn n (((j + 1 : ℕ) : ℤ), (i : ℤ)) 4 := by
        rw [← rhombIn_swap_iff, heq4]
        have : (4 : ZMod 6) + 3 = 1 := by decide
        rw [this, rhombIn_one_iff]; omega
      have hr5 : RhombIn n (((j + 1 : ℕ) : ℤ), (i : ℤ)) 5 := by
        rw [← rhombIn_swap_iff, heq5]
        have : (5 : ZMod 6) + 3 = 2 := by decide
        rw [this, rhombIn_two_iff]; omega
      have hs4 : s (((j + 1 : ℕ) : ℤ), (i : ℤ)) 4 = s ((j : ℤ), ((i - 1 : ℕ) : ℤ)) 1 := by
        have := hsym _ _ hr4; rw [heq4] at this
        have hk : (4 : ZMod 6) + 3 = 1 := by decide
        rw [hk] at this; exact this.symm
      have hs5 : s (((j + 1 : ℕ) : ℤ), (i : ℤ)) 5 = s ((j : ℤ), (i : ℤ)) 2 := by
        have := hsym _ _ hr5; rw [heq5] at this
        have hk : (5 : ZMod 6) + 3 = 2 := by decide
        rw [hk] at this; exact this.symm
      have hw4 : slack w (((j + 1 : ℕ) : ℤ), (i : ℤ)) 4 =
          slack w ((j : ℤ), ((i - 1 : ℕ) : ℤ)) 1 := by
        rw [← slack_swap w _ 4, heq4]; rfl
      have hw5 : slack w (((j + 1 : ℕ) : ℤ), (i : ℤ)) 5 =
          slack w ((j : ℤ), (i : ℤ)) 2 := by
        rw [← slack_swap w _ 5, heq5]; rfl
      have h2_prev := ih (by omega)
      have h1_cur := hslack1 (j + 1) i (by omega) hin
      have h1_prev := hslack1 j (i - 1) (by omega) (by omega)
      have hk11 : (1 : ZMod 6) + 1 = 2 := by decide
      have hk13 : (1 : ZMod 6) + 3 = 4 := by decide
      have hk14 : (1 : ZMod 6) + 4 = 5 := by decide
      rw [hk11, hk13, hk14, hw4, hw5] at hw_hex
      rw [hk11, hk13, hk14, hs4, hs5] at hs_hex
      linarith
  rcases p with ⟨x, y⟩
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [rhombIn_zero_iff] at hr
    have hx : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg (by omega)
    have hy : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg (by omega)
    simpa [hx, hy] using hslack0 x.toNat y.toNat (by omega) (by omega) (by omega)
  · rw [rhombIn_one_iff] at hr
    have hx : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg (by omega)
    have hy : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg (by omega)
    simpa [hx, hy] using hslack1 x.toNat y.toNat (by omega) (by omega)
  · rw [rhombIn_two_iff] at hr
    have hx : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg (by omega)
    have hy : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg (by omega)
    simpa [hx, hy] using hslack2 x.toNat y.toNat (by omega) (by omega)
  · rw [← slack_swap w _ 3, ← hsym _ _ hr]
    have hr' := hr.swap
    have hk : (3 : ZMod 6) + 3 = 0 := by decide
    rw [hk] at hr' ⊢
    rcases q_eq : (x, y) + u 3 with ⟨x', y'⟩
    rw [q_eq] at hr'
    rw [rhombIn_zero_iff] at hr'
    have hx : ((x'.toNat : ℕ) : ℤ) = x' := Int.toNat_of_nonneg (by omega)
    have hy : ((y'.toNat : ℕ) : ℤ) = y' := Int.toNat_of_nonneg (by omega)
    simpa [hx, hy] using hslack0 x'.toNat y'.toNat (by omega) (by omega) (by omega)
  · rw [← slack_swap w _ 4, ← hsym _ _ hr]
    have hr' := hr.swap
    have hk : (4 : ZMod 6) + 3 = 1 := by decide
    rw [hk] at hr' ⊢
    rcases q_eq : (x, y) + u 4 with ⟨x', y'⟩
    rw [q_eq] at hr'
    rw [rhombIn_one_iff] at hr'
    have hx : ((x'.toNat : ℕ) : ℤ) = x' := Int.toNat_of_nonneg (by omega)
    have hy : ((y'.toNat : ℕ) : ℤ) = y' := Int.toNat_of_nonneg (by omega)
    simpa [hx, hy] using hslack1 x'.toNat y'.toNat (by omega) (by omega)
  · rw [← slack_swap w _ 5, ← hsym _ _ hr]
    have hr' := hr.swap
    have hk : (5 : ZMod 6) + 3 = 2 := by decide
    rw [hk] at hr' ⊢
    rcases q_eq : (x, y) + u 5 with ⟨x', y'⟩
    rw [q_eq] at hr'
    rw [rhombIn_two_iff] at hr'
    have hx : ((x'.toNat : ℕ) : ℤ) = x' := Int.toNat_of_nonneg (by omega)
    have hy : ((y'.toNat : ℕ) : ℤ) = y' := Int.toNat_of_nonneg (by omega)
    simpa [hx, hy] using hslack2 x'.toNat y'.toNat (by omega) (by omega)

/-- Strict quadratic hive `gStrict (x, y) = -(x² + y² - x*y)` whose rhombus slack is
identically `+1` on every unit rhombus of `TriGrid`. -/
def gStrict (v : Vtx) : ℤ := -(v.1 * v.1 + v.2 * v.2 - v.1 * v.2)

/-- Perturbation height `hPert P v = gStrict (pi1 P v) + gStrict (pi0 P v)`. -/
def Puzzle.hPert {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K) (v : Vtx) : ℤ :=
  gStrict (pi1 P v) + gStrict (pi0 P v)

/-- At a rhombus whose diagonal has label `.ten`, or whose two triangles have the same type, the
slack of `hPert` depends only on the labels of the three edges leaving `p`. -/
lemma Puzzle.slack_hPert_eq {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {p : Vtx} {k : ZMod 6} (hr : RhombIn n p k)
    (hnonreg : P.edgeDir p k = .ten ∨ P.triType p (k - 1) = P.triType p k) :
    slack P.hPert p k =
      gStrict (w1Dir k (P.edgeDir p k)) -
      gStrict (w1Dir (k + 1) (P.edgeDir p (k + 1))) -
      gStrict (w1Dir (k - 1) (P.edgeDir p (k - 1))) +
      gStrict (w0Dir k (P.edgeDir p k)) -
      gStrict (w0Dir (k + 1) (P.edgeDir p (k + 1))) -
      gStrict (w0Dir (k - 1) (P.edgeDir p (k - 1))) := by
  have h1k := pi1_step_dir P hr.1 hr.2.1
  have h1p := pi1_step_dir P hr.1 hr.2.2.1
  have h1m := pi1_step_dir P hr.1 hr.2.2.2
  have h0k := pi0_step_dir P hr.1 hr.2.1
  have h0p := pi0_step_dir P hr.1 hr.2.2.1
  have h0m := pi0_step_dir P hr.1 hr.2.2.2
  have hv1 := P.validSector hr.1 hr.2.1 hr.2.2.1
  have hk' : (k - 1 : ZMod 6) + 1 = k := by ring
  have hv2 : ValidSector (k - 1) (P.edgeDir p (k - 1)) (P.outerDir p (k - 1)) (P.edgeDir p k) := by
    have := P.validSector hr.1 hr.2.2.2 (by rw [hk']; exact hr.2.1)
    rwa [hk'] at this
  have hnonreg' : P.edgeDir p k = .ten ∨
      triTypeOfPair (P.edgeDir p (k - 1)) (P.edgeDir p k) =
      triTypeOfPair (P.edgeDir p k) (P.edgeDir p (k + 1)) := by
    simpa [Puzzle.triType, hk'] using hnonreg
  have hw1_add : w1Dir k (P.edgeDir p k) =
      w1Dir (k + 1) (P.edgeDir p (k + 1)) + w1Dir (k - 1) (P.edgeDir p (k - 1)) := by
    have hkey : ∀ (k : ZMod 6) (ek ekp ekm o1 o2 : PuzzleLabel),
        ValidSector k ek o1 ekp → ValidSector (k - 1) ekm o2 ek →
        (ek = .ten ∨ triTypeOfPair ekm ek = triTypeOfPair ek ekp) →
        w1Dir k ek = w1Dir (k + 1) ekp + w1Dir (k - 1) ekm := by
      decide
    exact hkey k _ _ _ _ _ hv1 hv2 hnonreg'
  have hw0_add : w0Dir k (P.edgeDir p k) =
      w0Dir (k + 1) (P.edgeDir p (k + 1)) + w0Dir (k - 1) (P.edgeDir p (k - 1)) := by
    simp only [w0Dir]
    have hu : u k = u (k + 1) + u (k - 1) := by
      rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hu, hw1_add]; abel
  have hg_quad : ∀ a b c : Vtx,
      gStrict a + gStrict (a + (b + c)) - gStrict (a + b) - gStrict (a + c) =
      gStrict (b + c) - gStrict b - gStrict c := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; simp [gStrict]; ring
  simp only [slack, Puzzle.hPert, h1k, h1p, h1m, h0k, h0p, h0m]
  have h1 := hg_quad (pi1 P p) (w1Dir (k + 1) (P.edgeDir p (k + 1)))
    (w1Dir (k - 1) (P.edgeDir p (k - 1)))
  have h0 := hg_quad (pi0 P p) (w0Dir (k + 1) (P.edgeDir p (k + 1)))
    (w0Dir (k - 1) (P.edgeDir p (k - 1)))
  rw [← hw1_add] at h1; rw [← hw0_add] at h0
  linarith

/-- The slack of `hPert` vanishes at every rhombus with diagonal label `.ten`, and is positive at
every other rhombus whose two triangles have the same type. -/
lemma Puzzle.slack_hPert_spec {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {p : Vtx} {k : ZMod 6} (hr : RhombIn n p k) :
    (P.edgeDir p k = .ten → slack P.hPert p k = 0) ∧
    (P.edgeDir p k ≠ .ten → P.triType p (k - 1) = P.triType p k → 0 < slack P.hPert p k) := by
  have hv1 := P.validSector hr.1 hr.2.1 hr.2.2.1
  have hk' : (k - 1 : ZMod 6) + 1 = k := by ring
  have hv2 : ValidSector (k - 1) (P.edgeDir p (k - 1)) (P.outerDir p (k - 1)) (P.edgeDir p k) := by
    have := P.validSector hr.1 hr.2.2.2 (by rw [hk']; exact hr.2.1)
    rwa [hk'] at this
  have hkey : ∀ (k : ZMod 6) (ek ekp ekm o1 o2 : PuzzleLabel),
      ValidSector k ek o1 ekp → ValidSector (k - 1) ekm o2 ek →
      (ek = .ten →
        gStrict (w1Dir k ek) - gStrict (w1Dir (k + 1) ekp) - gStrict (w1Dir (k - 1) ekm) +
        gStrict (w0Dir k ek) - gStrict (w0Dir (k + 1) ekp) - gStrict (w0Dir (k - 1) ekm) = 0) ∧
      (ek ≠ .ten → triTypeOfPair ekm ek = triTypeOfPair ek ekp →
        0 < gStrict (w1Dir k ek) - gStrict (w1Dir (k + 1) ekp) - gStrict (w1Dir (k - 1) ekm) +
            gStrict (w0Dir k ek) - gStrict (w0Dir (k + 1) ekp) - gStrict (w0Dir (k - 1) ekm)) := by
    decide
  have hres := hkey k _ _ _ _ _ hv1 hv2
  have htt : P.triType p (k - 1) = triTypeOfPair (P.edgeDir p (k - 1)) (P.edgeDir p k) := by
    simp [Puzzle.triType, hk']
  constructor
  · intro hten
    rw [P.slack_hPert_eq hr (Or.inl hten)]
    exact hres.1 hten
  · intro hne heq
    rw [P.slack_hPert_eq hr (Or.inr heq)]
    exact hres.2 hne (by simpa [Puzzle.triType, hk'] using heq)

private lemma wellFounded_gentleStep_rev {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (hno : ¬ P.HasGentleLoop) :
    WellFounded (fun e₂ e₁ : Vtx × ZMod 6 => P.GentleStep e₁ e₂) := by
  classical
  have hirr : ∀ e : Vtx × ZMod 6, ¬ Relation.TransGen P.GentleStep e e := fun e h => hno ⟨e, h⟩
  let reach (e : Vtx × ZMod 6) : Finset (Vtx × ZMod 6) :=
    P.regEdgeFinset.filter (fun d => Relation.TransGen P.GentleStep e d)
  have hsub : ∀ {e₁ e₂ : Vtx × ZMod 6}, P.GentleStep e₁ e₂ → (reach e₂).card < (reach e₁).card := by
    intro e₁ e₂ hstep
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨e₂, ?_, ?_⟩
      · simp only [reach, Finset.mem_filter, Puzzle.mem_regEdgeFinset]
        exact ⟨hstep.2.1, Relation.TransGen.single hstep⟩
      · intro hmem
        exact hirr e₂ (Finset.mem_filter.mp hmem).2
    · intro d hd
      simp only [reach, Finset.mem_filter] at hd ⊢
      exact ⟨hd.1, Relation.TransGen.head hstep hd.2⟩
  exact Subrelation.wf (fun h => hsub h) (InvImage.wf (fun e => (reach e).card) wellFounded_lt)

private def notaryWeight {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (hno : ¬ P.HasGentleLoop) : Vtx × ZMod 6 → ℤ :=
  (wellFounded_gentleStep_rev P hno).fix fun e rec =>
    let outs := P.regEdgeFinset.filter (fun e' => P.GentleStep e e')
    if _ : outs.Nonempty then
      outs.attach.sum (fun ⟨e', he'⟩ => rec e' (Finset.mem_filter.mp he').2)
    else 1

private lemma notaryWeight_eq {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (hno : ¬ P.HasGentleLoop) (e : Vtx × ZMod 6) :
    notaryWeight P hno e =
      if (P.regEdgeFinset.filter (fun e' => P.GentleStep e e')).Nonempty then
        ∑ e' ∈ P.regEdgeFinset.filter (fun e' => P.GentleStep e e'), notaryWeight P hno e'
      else 1 := by
  unfold notaryWeight
  rw [WellFounded.fix_eq]
  dsimp only
  split_ifs with h
  · exact Finset.sum_attach (P.regEdgeFinset.filter (fun e' => P.GentleStep e e'))
      (fun e' => (wellFounded_gentleStep_rev P hno).fix _ e')
  · rfl

private lemma notaryWeight_pos {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (hno : ¬ P.HasGentleLoop) (e : Vtx × ZMod 6) :
    1 ≤ notaryWeight P hno e := by
  refine (wellFounded_gentleStep_rev P hno).induction (C := fun e => 1 ≤ notaryWeight P hno e) e
    fun e ih => ?_
  rw [notaryWeight_eq]
  split_ifs with h
  · obtain ⟨e₀, he₀⟩ := h
    have hstep : P.GentleStep e e₀ := (Finset.mem_filter.mp he₀).2
    have hle : notaryWeight P hno e₀ ≤
        ∑ e' ∈ P.regEdgeFinset.filter (fun e' => P.GentleStep e e'), notaryWeight P hno e' := by
      refine Finset.single_le_sum (fun e' he' => ?_) he₀
      have := ih e' (Finset.mem_filter.mp he').2; omega
    linarith [ih e₀ hstep]
  · exact le_rfl

private lemma exists_notaryWeight {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (hno : ¬ P.HasGentleLoop) :
    ∃ nw : Vtx × ZMod 6 → ℤ,
      (∀ e, nw e =
        if (P.regEdgeFinset.filter (fun e' => P.GentleStep e e')).Nonempty then
          ∑ e' ∈ P.regEdgeFinset.filter (fun e' => P.GentleStep e e'), nw e'
        else 1) ∧
      (∀ e, 1 ≤ nw e) :=
  ⟨notaryWeight P hno, notaryWeight_eq P hno, notaryWeight_pos P hno⟩

/-- Computable `Fin 3` encoding of `PuzzleLabel` for fast finite decidability. -/
def labelOfFin3 : Fin 3 → PuzzleLabel
  | ⟨0, _⟩ => .zero
  | ⟨1, _⟩ => .one
  | ⟨2, _⟩ => .ten

/-- The inverse encoding of `labelOfFin3`. -/
def fin3OfLabel : PuzzleLabel → Fin 3
  | .zero => 0
  | .one => 1
  | .ten => 2

/-- Decoding the code of a label returns the label. -/
lemma labelOfFin3_fin3OfLabel (l : PuzzleLabel) : labelOfFin3 (fin3OfLabel l) = l := by
  cases l <;> rfl

/-- Local validity of `e` (existence of outer labels `o` making all 6 sectors valid). -/
def LocalValidEdges (e : ZMod 6 → PuzzleLabel) : Prop :=
  ∀ k : ZMod 6, ∃ o : Fin 3, ValidSector k (e k) (labelOfFin3 o) (e (k + 1))

instance (e : ZMod 6 → PuzzleLabel) : Decidable (LocalValidEdges e) := by
  unfold LocalValidEdges; infer_instance

/-- A valid configuration of inner and outer labels has locally valid inner edges. -/
lemma localValidEdges_of_localValid {e o : ZMod 6 → PuzzleLabel} (hv : LocalValid e o) :
    LocalValidEdges e := fun k =>
  ⟨fin3OfLabel (o k), by rw [labelOfFin3_fin3OfLabel]; exact hv k⟩

/-- The six labels around a vertex with codes `a0, …, a5`, for finite checks by `decide`. -/
def mkEdgeVec (a0 a1 a2 a3 a4 a5 : Fin 3) : ZMod 6 → PuzzleLabel :=
  ![labelOfFin3 a0, labelOfFin3 a1, labelOfFin3 a2,
    labelOfFin3 a3, labelOfFin3 a4, labelOfFin3 a5]

private lemma local_notary_hexagon_dec :
    ∀ (a0 a1 a2 a3 a4 a5 : Fin 3) (k ko : ZMod 6),
      LocalValidEdges (mkEdgeVec a0 a1 a2 a3 a4 a5) →
      (if LocalOut (mkEdgeVec a0 a1 a2 a3 a4 a5) ko ∧
          (k = ko ∨ (LocalIn (mkEdgeVec a0 a1 a2 a3 a4 a5) k ∧ IsGentleTurn (k + 3) ko))
        then (1 : ℤ) else 0) +
      (if LocalOut (mkEdgeVec a0 a1 a2 a3 a4 a5) ko ∧
          (k + 1 = ko ∨ (LocalIn (mkEdgeVec a0 a1 a2 a3 a4 a5) (k + 1) ∧ IsGentleTurn (k + 1 + 3) ko))
        then 1 else 0) =
      (if LocalOut (mkEdgeVec a0 a1 a2 a3 a4 a5) ko ∧
          (k + 3 = ko ∨ (LocalIn (mkEdgeVec a0 a1 a2 a3 a4 a5) (k + 3) ∧ IsGentleTurn (k + 3 + 3) ko))
        then 1 else 0) +
      (if LocalOut (mkEdgeVec a0 a1 a2 a3 a4 a5) ko ∧
          (k + 4 = ko ∨ (LocalIn (mkEdgeVec a0 a1 a2 a3 a4 a5) (k + 4) ∧ IsGentleTurn (k + 4 + 3) ko))
        then 1 else 0) := by
  decide

private lemma local_in_has_gentle_out_dec :
    ∀ (a0 a1 a2 a3 a4 a5 : Fin 3) (ki : ZMod 6),
      LocalValidEdges (mkEdgeVec a0 a1 a2 a3 a4 a5) →
      LocalIn (mkEdgeVec a0 a1 a2 a3 a4 a5) ki →
      ∃ ko : ZMod 6, LocalOut (mkEdgeVec a0 a1 a2 a3 a4 a5) ko ∧ IsGentleTurn (ki + 3) ko := by
  decide

private lemma local_notary_hexagon (e : ZMod 6 → PuzzleLabel) (hv : LocalValidEdges e)
    (w : ZMod 6 → ℤ)
    (hnon : ∀ k, ¬ LocalOut e k → ¬ LocalIn e k → w k = 0)
    (hin : ∀ ki, LocalIn e ki →
      w ki = ∑ ko ∈ (Finset.univ : Finset (ZMod 6)).filter
        (fun ko => LocalOut e ko ∧ IsGentleTurn (ki + 3) ko), w ko)
    (k : ZMod 6) :
    w k + w (k + 1) = w (k + 3) + w (k + 4) := by
  have hexp : ∀ j : ZMod 6, w j =
      ∑ ko : ZMod 6,
        (if LocalOut e ko ∧ (j = ko ∨ (LocalIn e j ∧ IsGentleTurn (j + 3) ko)) then (1 : ℤ) else 0)
          * w ko := by
    intro j
    by_cases ho : LocalOut e j
    · have hni : ¬ LocalIn e j := by
        intro hi
        rcases ho with ⟨hne, h0 | h1⟩ <;> rcases hi with ⟨_, h0' | h1'⟩
        · exact hne (h0'.trans h0.symm)
        · rw [h0] at h1'; cases h1'
        · rw [h1] at h0'; cases h0'
        · exact hne (h1.trans h1'.symm)
      have hterm : ∀ ko : ZMod 6,
          (if LocalOut e ko ∧ (j = ko ∨ (LocalIn e j ∧ IsGentleTurn (j + 3) ko)) then (1 : ℤ) else 0)
            * w ko = if ko = j then w j else 0 := by
        intro ko
        by_cases hkj : ko = j
        · subst hkj; simp [ho]
        · have hne : j ≠ ko := Ne.symm hkj
          simp [hni, hkj, hne]
      simp [hterm]
    · by_cases hi : LocalIn e j
      · rw [hin j hi, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ko _ => ?_
        by_cases hko : LocalOut e ko ∧ IsGentleTurn (j + 3) ko
        · simp [hko, hi]
        · have hneg : ¬ (LocalOut e ko ∧ (j = ko ∨ (LocalIn e j ∧ IsGentleTurn (j + 3) ko))) := by
            rintro ⟨h1, rfl | ⟨_, h2⟩⟩
            · exact ho h1
            · exact hko ⟨h1, h2⟩
          simp [hko, hneg]
      · rw [hnon j ho hi]
        symm; apply Finset.sum_eq_zero; intro ko _
        by_cases hjk : j = ko
        · subst hjk; simp [ho]
        · simp [hi, hjk]
  rw [hexp k, hexp (k + 1), hexp (k + 3), hexp (k + 4),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ko _ => ?_
  rw [← add_mul, ← add_mul]
  congr 1
  have hef : e = mkEdgeVec (fin3OfLabel (e 0)) (fin3OfLabel (e 1)) (fin3OfLabel (e 2))
      (fin3OfLabel (e 3)) (fin3OfLabel (e 4)) (fin3OfLabel (e 5)) := by
    funext x
    rcases direction_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mkEdgeVec, labelOfFin3_fin3OfLabel]
  rw [hef] at hv ⊢
  exact local_notary_hexagon_dec (fin3OfLabel (e 0)) (fin3OfLabel (e 1)) (fin3OfLabel (e 2))
    (fin3OfLabel (e 3)) (fin3OfLabel (e 4)) (fin3OfLabel (e 5)) k ko hv

private lemma local_in_has_gentle_out (e : ZMod 6 → PuzzleLabel) (hv : LocalValidEdges e)
    (ki : ZMod 6) (hi : LocalIn e ki) :
    ∃ ko : ZMod 6, LocalOut e ko ∧ IsGentleTurn (ki + 3) ko := by
  have hef : e = mkEdgeVec (fin3OfLabel (e 0)) (fin3OfLabel (e 1)) (fin3OfLabel (e 2))
      (fin3OfLabel (e 3)) (fin3OfLabel (e 4)) (fin3OfLabel (e 5)) := by
    funext x
    rcases direction_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mkEdgeVec, labelOfFin3_fin3OfLabel]
  rw [hef] at hv hi ⊢
  exact local_in_has_gentle_out_dec (fin3OfLabel (e 0)) (fin3OfLabel (e 1)) (fin3OfLabel (e 2))
    (fin3OfLabel (e 3)) (fin3OfLabel (e 4)) (fin3OfLabel (e 5)) ki hv hi

private lemma exists_bound_slack (n : ℕ) (f : Vtx → ℤ) :
    ∃ M : ℤ, 0 < M ∧ ∀ p k, RhombIn n p k → |slack f p k| < M := by
  let S : Finset (Vtx × ZMod 6) := triFinset n ×ˢ Finset.univ
  let g : Vtx × ZMod 6 → ℤ := fun e => |slack f e.1 e.2|
  refine ⟨1 + ∑ e ∈ S, g e, ?_, fun p k hr => ?_⟩
  · have hnn : 0 ≤ ∑ e ∈ S, g e := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    omega
  · have hmem : (p, k) ∈ S := Finset.mem_product.mpr ⟨mem_triFinset.mpr hr.1, Finset.mem_univ k⟩
    have hsplit : ∑ e ∈ S, g e = g (p, k) + ∑ e ∈ S.erase (p, k), g e :=
      (Finset.add_sum_erase S g hmem).symm
    have hrest : 0 ≤ ∑ e ∈ S.erase (p, k), g e :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    change g (p, k) < 1 + ∑ e ∈ S, g e
    omega

/-- Witness hive for a puzzle without gentle loops (KTW Proposition 3 & Theorem 6):
there exists `w : Vtx → ℤ` with `IsIntHive n w` whose flat rhombi are those with diagonal label
`.ten` in `P`. -/
theorem Puzzle.exists_witness_hive {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (hno : ¬ P.HasGentleLoop) :
    ∃ w : Vtx → ℤ, IsIntHive n w ∧
      ∀ p k, RhombIn n p k → (slack w p k = 0 ↔ P.edgeDir p k = .ten) := by
  obtain ⟨nw, hnw_eq, hnw_pos⟩ := exists_notaryWeight P hno
  let s0 : Vtx → ZMod 6 → ℤ := fun p k =>
    if P.IsRegEdge p k then nw (p, k)
    else if P.IsRegEdge (p + u k) (k + 3) then nw (p + u k, k + 3)
    else 0
  have hs0_sym : ∀ p k, RhombIn n p k → s0 (p + u k) (k + 3) = s0 p k := by
    intro p k _
    have hk : (k + 3 : ZMod 6) + 3 = k := by
      rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    dsimp only [s0]
    rw [add_u_add_u_three, hk]
    by_cases h1 : P.IsRegEdge p k
    · have h2 := P.not_isRegEdge_rev h1; simp [h1, h2]
    · by_cases h2 : P.IsRegEdge (p + u k) (k + 3)
      · simp [h1, h2]
      · simp [h1, h2]
  have hs0_hex : ∀ p, p ∈ TriGrid.Inner n → ∀ k : ZMod 6,
      s0 p k + s0 p (k + 1) = s0 p (k + 3) + s0 p (k + 4) := by
    intro p hp k
    apply local_notary_hexagon (P.edgeDir p) (localValidEdges_of_localValid (P.localValid_of_inner hp))
      (s0 p)
    · intro j ho hi
      rw [P.localOut_iff_isRegEdge hp] at ho
      rw [P.localIn_iff_isRegEdge_rev hp] at hi
      simp [s0, ho, hi]
    · intro ki hi
      have hreg : P.IsRegEdge (p + u ki) (ki + 3) := (P.localIn_iff_isRegEdge_rev hp ki).mp hi
      have hnot : ¬ P.IsRegEdge p ki := fun ho => P.not_isRegEdge_rev ho hreg
      have hs0_ki : s0 p ki = nw (p + u ki, ki + 3) := by
        simp [s0, hnot, hreg]
      rw [hs0_ki, hnw_eq]
      obtain ⟨ko0, hko0_out, hko0_g⟩ := local_in_has_gentle_out (P.edgeDir p)
        (localValidEdges_of_localValid (P.localValid_of_inner hp)) ki hi
      have hpp := add_u_add_u_three p ki
      have hne : (P.regEdgeFinset.filter (fun e' => P.GentleStep (p + u ki, ki + 3) e')).Nonempty := by
        refine ⟨(p, ko0), ?_⟩
        rw [Finset.mem_filter, P.mem_regEdgeFinset]
        exact ⟨(P.localOut_iff_isRegEdge hp ko0).mp hko0_out,
          hreg, (P.localOut_iff_isRegEdge hp ko0).mp hko0_out, hpp.symm, hko0_g⟩
      rw [ite_eq_left hne]
      refine Finset.sum_nbij (fun d => d.2) ?_ ?_ ?_ ?_
      · intro ⟨q, ko⟩ hmem
        rw [Finset.mem_filter, P.mem_regEdgeFinset] at hmem
        have hq : q = p := hmem.2.2.2.1.trans hpp
        subst hq
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (P.localOut_iff_isRegEdge hp ko).mpr hmem.1, hmem.2.2.2.2⟩
      · intro ⟨q1, k1⟩ h1 ⟨q2, k2⟩ h2 hEq
        rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
        have hq1 : q1 = p := h1.2.2.2.1.trans hpp
        have hq2 : q2 = p := h2.2.2.2.1.trans hpp
        simp only at hEq
        exact Prod.ext (hq1.trans hq2.symm) hEq
      · intro ko hko
        rw [Finset.mem_coe, Finset.mem_filter] at hko
        refine ⟨(p, ko), ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter, P.mem_regEdgeFinset]
        exact ⟨(P.localOut_iff_isRegEdge hp ko).mp hko.2.1,
          hreg, (P.localOut_iff_isRegEdge hp ko).mp hko.2.1, hpp.symm, hko.2.2⟩
      · intro ⟨q, ko⟩ hmem
        rw [Finset.mem_filter, P.mem_regEdgeFinset] at hmem
        have hq : q = p := hmem.2.2.2.1.trans hpp
        subst hq
        simp [s0, hmem.1]
  obtain ⟨w0, hw0⟩ := exists_height_of_hexagon n s0 hs0_sym hs0_hex
  obtain ⟨M, hMpos, hM_bound⟩ := exists_bound_slack n P.hPert
  let w : Vtx → ℤ := fun v => M * w0 v + P.hPert v
  have hslack_w : ∀ p k, RhombIn n p k → slack w p k = M * s0 p k + slack P.hPert p k := by
    intro p k hr
    have h1 : slack w p k = M * slack w0 p k + slack P.hPert p k := by
      simp [slack, w]; ring
    rw [h1, hw0 p k hr]
  refine ⟨w, fun p k hr => ?_, fun p k hr => ?_⟩
  · rw [hslack_w p k hr]
    by_cases hten : P.edgeDir p k = .ten
    · have hnr1 : ¬ P.IsRegEdge p k := fun h => P.edgeDir_ne_ten_of_isRegEdge h hten
      have hnr2 : ¬ P.IsRegEdge (p + u k) (k + 3) := fun h =>
        P.edgeDir_ne_ten_of_isRegEdge h (by rw [P.edgeDir_rev]; exact hten)
      have hs0z : s0 p k = 0 := by simp [s0, hnr1, hnr2]
      rw [hs0z, (P.slack_hPert_spec hr).1 hten]; omega
    · by_cases hreg : P.triType p (k - 1) ≠ P.triType p k
      · have hs0_ge1 : 1 ≤ s0 p k := by
          rcases P.isRegEdge_or_rev hr hreg with h1 | h2
          · simp only [s0, ite_eq_left h1]; exact hnw_pos (p, k)
          · have h1 : ¬ P.IsRegEdge p k := fun h => P.not_isRegEdge_rev h h2
            simp only [s0, ite_eq_right h1, ite_eq_left h2]
            exact hnw_pos (p + u k, k + 3)
        have hM := hM_bound p k hr
        have habs := neg_abs_le (slack P.hPert p k)
        nlinarith
      · push Not at hreg
        have hnr1 : ¬ P.IsRegEdge p k := fun h => h.2.1 hreg
        have hnr2 : ¬ P.IsRegEdge (p + u k) (k + 3) := by
          intro h2
          have hL : P.triType (p + u k) ((k + 3) - 1) = P.triType p k := by
            have : (k + 3 : ZMod 6) - 1 = k + 2 := by ring
            rw [this]; exact P.triType_rev_right hr
          have hR : P.triType (p + u k) (k + 3) = P.triType p (k - 1) := P.triType_rev_left hr
          exact h2.2.1 (by rw [hL, hR, hreg])
        have hs0z : s0 p k = 0 := by simp [s0, hnr1, hnr2]
        rw [hs0z]; linarith [(P.slack_hPert_spec hr).2 hten hreg]
  · rw [hslack_w p k hr]
    constructor
    · intro hz
      by_contra hten
      by_cases hreg : P.triType p (k - 1) ≠ P.triType p k
      · have hs0_ge1 : 1 ≤ s0 p k := by
          rcases P.isRegEdge_or_rev hr hreg with h1 | h2
          · simp only [s0, ite_eq_left h1]; exact hnw_pos (p, k)
          · have h1 : ¬ P.IsRegEdge p k := fun h => P.not_isRegEdge_rev h h2
            simp only [s0, ite_eq_right h1, ite_eq_left h2]
            exact hnw_pos (p + u k, k + 3)
        have hM := hM_bound p k hr
        have habs := neg_abs_le (slack P.hPert p k)
        nlinarith
      · push Not at hreg
        have hnr1 : ¬ P.IsRegEdge p k := fun h => h.2.1 hreg
        have hnr2 : ¬ P.IsRegEdge (p + u k) (k + 3) := by
          intro h2
          have hL : P.triType (p + u k) ((k + 3) - 1) = P.triType p k := by
            have : (k + 3 : ZMod 6) - 1 = k + 2 := by ring
            rw [this]; exact P.triType_rev_right hr
          have hR : P.triType (p + u k) (k + 3) = P.triType p (k - 1) := P.triType_rev_left hr
          exact h2.2.1 (by rw [hL, hR, hreg])
        have hs0z : s0 p k = 0 := by simp [s0, hnr1, hnr2]
        rw [hs0z] at hz
        linarith [(P.slack_hPert_spec hr).2 hten hreg]
    · intro hten
      have hnr1 : ¬ P.IsRegEdge p k := fun h => P.edgeDir_ne_ten_of_isRegEdge h hten
      have hnr2 : ¬ P.IsRegEdge (p + u k) (k + 3) := fun h =>
        P.edgeDir_ne_ten_of_isRegEdge h (by rw [P.edgeDir_rev]; exact hten)
      have hs0z : s0 p k = 0 := by simp [s0, hnr1, hnr2]
      rw [hs0z, (P.slack_hPert_spec hr).1 hten]; ring

/-- **KTW Theorem 6.** A puzzle `P : Puzzle n I J K` with `#I = #J = #K = k` and no gentle
loops is rigid (`∀ Q : Puzzle n I J K, Q = P`). -/
theorem Puzzle.rigid_of_no_gentle_loop {n k : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range n) (hJ : J ⊆ range n) (hK : K ⊆ range n)
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (P : Puzzle n I J K) (hno : ¬ P.HasGentleLoop) :
    P.IsRigid := by
  obtain ⟨w, hw_hive, hw_flat⟩ := P.exists_witness_hive hno
  let w' : Vtx → ℤ := fun v => if v ∈ Tri n then w v - w (0, 0) else 0
  have hslack' : ∀ p k, RhombIn n p k → slack w' p k = slack w p k := fun p k hr => by
    simp only [slack, w', hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_true]; ring
  have hb := hasBoundary_shift n w
  intro Q
  have hP := puzzle_horn_slack_eq hI hJ hK P hb
  have hQ := puzzle_horn_slack_eq hI hJ hK Q hb
  have hP0 : ∑ r ∈ P.rhombi, slack w' r.1 (dirZMod r.2) = 0 := by
    apply Finset.sum_eq_zero; intro ⟨p, d⟩ hr
    rw [P.mem_rhombi] at hr
    have hrin := P.rhombIn_of_ten hr
    rw [hslack' p (dirZMod d) hrin]
    exact (hw_flat p (dirZMod d) hrin).mpr (by rw [P.edgeDir_dirZMod]; exact hr)
  have hQ0 : ∑ r ∈ Q.rhombi, slack w' r.1 (dirZMod r.2) = 0 := by linarith
  have hsub : Q.rhombi ⊆ P.rhombi := by
    intro ⟨p, d⟩ hr
    have hnn : ∀ r ∈ Q.rhombi, 0 ≤ slack w' r.1 (dirZMod r.2) := by
      intro ⟨p', d'⟩ hr'
      have hrin := Q.rhombIn_of_ten (Q.mem_rhombi.mp hr')
      rw [hslack' p' (dirZMod d') hrin]
      exact hw_hive p' (dirZMod d') hrin
    have hrin := Q.rhombIn_of_ten (Q.mem_rhombi.mp hr)
    have hzero : slack w p (dirZMod d) = 0 := by
      rw [← hslack' p (dirZMod d) hrin]
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hQ0 ⟨p, d⟩ hr
    have hten : P.edgeDir p (dirZMod d) = .ten := (hw_flat p (dirZMod d) hrin).mp hzero
    rw [P.mem_rhombi, ← P.edgeDir_dirZMod]; exact hten
  have hcard : Q.rhombi.card = P.rhombi.card := by
    rw [Q.card_rhombi hI hJ hK hcI hcJ hcK, P.card_rhombi hI hJ hK hcI hcJ hcK]
  exact Puzzle.eq_of_rhombi_eq (Finset.eq_of_subset_of_card_le hsub hcard.ge)

end Hive
