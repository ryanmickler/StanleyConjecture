import StanleyConj.MacdonaldOpenCones

/-!
# Projecting the integral star at a pivot

Mickler, *Macdonald Littlewood-Richardson coefficients via congruences*,
`hidden_structure_2/wall_factorization_2.tex`, blob
`0c766efe5fd62ec886e7a796b6f7aebf3c27cf9e`, lemmas `lem:trisplitting`
and `lem:starproj`. See also *Wall factorization on a single route
triangulation*, `b0e09dd:notes/bdd_route_walls.md`, §§1 and 3.

In splitting coordinates a table is specified by its projected margin
vector and the pivot amount minus a nonnegative correction. The correction
counts the off-window boxes for a board with a full pivot row and column.
We use the integral formulation of a unimodular triangulation: a
downward-closed family of supports providing unique nonnegative integral
coordinates at every lattice point of the generated monoid.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Wall

namespace Cone

variable {E M K : Type} [DecidableEq E] [Fintype E] [AddCommGroup M] [Field K]

/-- Combinatorial data of an integral triangulation of a generated monoid.
The coordinates themselves determine their open face. -/
structure Tiling (D : (E → ℕ) →+ M) (A : Finset (Finset E)) : Prop where
  /-- Every subset of a face is a face. -/
  down : ∀ {S T}, S ⊆ T → T ∈ A → S ∈ A
  /-- Every attainable point has a representative supported on a face. -/
  cover : ∀ a, ∃ b, live b ∈ A ∧ D b = D a
  /-- Two such representatives of the same point coincide. -/
  unique : ∀ a b, live a ∈ A → live b ∈ A → D a = D b → a = b

omit [DecidableEq E] in
/-- Every face of an integral tiling has unique integral coordinates. -/
theorem Tiling.independent {D : (E → ℕ) →+ M} {A : Finset (Finset E)}
    (hA : Tiling D A) (S : Finset E) (hS : S ∈ A) : Independent D S :=
  fun a b ha hb => hA.unique a b (hA.down ha hS) (hA.down hb hS)

omit [DecidableEq E] in
/-- There is just one nonzero open-cell indicator at an attainable point. -/
theorem Tiling.eval_cell {D : (E → ℕ) →+ M} {A : Finset (Finset E)}
    (hA : Tiling D A) (f : Finset E → K) {a : E → ℕ} (ha : live a ∈ A) :
    ∑ S ∈ A, f S * cell D S (D a) = f (live a) := by
  classical
  rw [sum_eq_single_of_mem _ ha]
  · have h : Member D (live a) (D a) := ⟨a, rfl, rfl⟩
    simp [cell, h]
  · intro S hS hne
    have h : ¬ Member D S (D a) := by
      rintro ⟨b, hb, hm⟩
      have he := hA.unique b a (hb.symm ▸ hS) ha hm
      exact hne (by rw [← hb, he])
    simp [cell, h]

/-- A weight determined by the projected margin gives the same rational
sum on two integral tilings. This uses a single character on the lattice. -/
theorem Tiling.compare {D : (E → ℕ) →+ M} {A B : Finset (Finset E)}
    (hA : Tiling D A) (hB : Tiling D B) (χ : M → K) (hzero : χ 0 = 1)
    (hmul : ∀ a b, χ (a+b) = χ a * χ b) (hne : ∀ e, χ (ray D e) ≠ 1)
    (f g : Finset E → K)
    (hw : ∀ a b, live a ∈ A → live b ∈ B → D a = D b → f (live a) = g (live b)) :
    ∑ S ∈ A, f S * ∏ e ∈ S, χ (ray D e) / (1 - χ (ray D e)) =
    ∑ S ∈ B, g S * ∏ e ∈ S, χ (ray D e) / (1 - χ (ray D e)) := by
  classical
  apply eval_identity D χ hzero hmul hne A B f g hA.independent hB.independent
  intro m
  by_cases hm : ∃ a, D a = m
  · obtain ⟨a, rfl⟩ := hm
    obtain ⟨b, hb, hba⟩ := hA.cover a
    obtain ⟨c, hc, hca⟩ := hB.cover a
    rw [← hba, hA.eval_cell f hb, hba, ← hca, hB.eval_cell g hc]
    exact hw b c hb hc (hba.trans hca.symm)
  · have hz (S : Finset E) : ¬ Member D S m := by
      rintro ⟨a, _, ha⟩
      exact hm ⟨a, ha⟩
    simp [cell, hz]

/-- Adjoin a pivot ray to the projected lattice. The `none` coordinate
is its amount. The first splitting coordinate subtracts the correction
from that amount. -/
def liftMap (D : (E → ℕ) →+ M) (off : (E → ℕ) →+ ℕ) :
    (Option E → ℕ) →+ ℤ × M where
  toFun a := ((a none : ℤ) - off (fun i => a (some i)), D (fun i => a (some i)))
  map_zero' := by
    change ((0 : ℤ) - ↑(off 0), D 0) = 0
    simp
  map_add' a b := by
    let x := fun i => a (some i)
    let y := fun i => b (some i)
    change (((a none + b none : ℕ) : ℤ) - off (x+y), D (x+y)) =
      ((a none : ℤ) - off x + ((b none : ℤ) - off y), D x + D y)
    rw [map_add, map_add, Nat.cast_add, Nat.cast_add]
    congr 1
    abel

/-- The open faces in the star, with the pivot omitted. -/
def star (A : Finset (Finset (Option E))) : Finset (Finset E) :=
  univ.filter fun S => insert none (S.image some) ∈ A

/-- How to recognize a projected face. -/
@[simp] theorem mem_star {A : Finset (Finset (Option E))} {S : Finset E} :
    S ∈ star A ↔ insert none (S.image some) ∈ A := by simp [star]

/-- The canonical lift has splitting coordinate one, so every representation
of its image must use the pivot. -/
def liftOne (off : (E → ℕ) →+ ℕ) (a : E → ℕ) : Option E → ℕ
  | none => off a + 1
  | some e => a e

/-- Positive pivot amounts insert the pivot into the support. -/
theorem live_pivot {a : Option E → ℕ} (ha : a none ≠ 0) :
    live a = insert none ((live fun e => a (some e)).image some) := by
  ext e
  cases e <;> simp [ha]

omit [DecidableEq E] [Fintype E] in
/-- The canonical lift maps to the prescribed splitting coordinates. -/
theorem lift_one (D : (E → ℕ) →+ M) (off : (E → ℕ) →+ ℕ) (a : E → ℕ) :
    liftMap D off (liftOne off a) = (1, D a) := by
  change (((off a + 1 : ℕ) : ℤ) - off a, D a) = _
  simp

/-- Integral star projection. Every projected point is covered. Two open
faces cannot represent the same point since each representative lifts
to the same point at splitting coordinate one. -/
theorem Tiling.star {D : (E → ℕ) →+ M} {off : (E → ℕ) →+ ℕ}
    {A : Finset (Finset (Option E))} (hA : Tiling (liftMap D off) A) :
    Tiling D (Cone.star A) where
  down := by
    intro S T hST hT
    exact mem_star.mpr (hA.down (insert_subset_insert none (image_mono some hST)) (mem_star.mp hT))
  cover := by
    intro a
    obtain ⟨b, hb, he⟩ := hA.cover (liftOne off a)
    rw [lift_one] at he
    have hn : b none ≠ 0 := by
      have h := congrArg Prod.fst he
      change (b none : ℤ) - off (fun i => b (some i)) = 1 at h
      omega
    rw [live_pivot hn] at hb
    exact ⟨fun i => b (some i), mem_star.mpr hb, congrArg Prod.snd he⟩
  unique := by
    intro a b ha hb he
    have mem (c : E → ℕ) (hc : live c ∈ Cone.star A) : live (liftOne off c) ∈ A := by
      rw [live_pivot (show liftOne off c none ≠ 0 by simp [liftOne])]
      exact mem_star.mp hc
    have eq := hA.unique _ _ (mem _ ha) (mem _ hb) (by rw [lift_one, lift_one, he])
    exact funext fun e => congrFun eq (some e)

end Cone

end MacdonaldFlow.Wall
