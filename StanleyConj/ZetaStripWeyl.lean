import StanleyConj.ZetaStanleyChambers
import StanleyConj.ZetaStripQuadrics

/-!
# The geometric Weyl group of the matrix cone for n ≥ 4

This proves the upper inclusion left open in `ZetaGeometricWeyl` and the
Weyl group assertion of §3 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026)
in the diagonal normalizer convention of `GenGeometricWeyl`. The argument
uses the scheme product equations instead of a classification of components.
The permuted supports of permutation matrices determine the two rulings
of the grid and then determine the action on B.
-/

open Geo
namespace UnionCorr.StripCone
noncomputable section
open WeylInv MonSymm
variable {n : ℕ} {e : Equiv.Perm (YCoord n)}
local notation "I" => tangentConeIdeal (Yideal n)

/-- Each row contains just one nonzero A entry after the permutation.
Indeed choosing one in every row exhausts the original matching. The
corresponding B entry must then be nonzero as well. -/
theorem matching_unique (hn : 4 ≤ n) (he : e ∈ monSymm I)
    (s : Equiv.Perm (Fin n)) (i j : Fin n)
    (h : matching s (e (.c (.A i j))) ≠ 0) :
    matching s (e (.c (.B j i))) ≠ 0 ∧
      ∀ k, matching s (e (.c (.A i k))) ≠ 0 → j = k := by
  choose col hcol using matching_row hn he s
  choose row tgt ht using fun r => map_A hn he r (col r)
  have hrow (r) : e (.c (.A r (col r))) = .c (.A (row r) (s (row r))) := by
    have h' := (hcol r).1
    rw [ht, matching_A] at h'
    rw [ht, h']
  have hinj : Function.Injective row := by
    intro r t hrt
    have h' := e.injective ((hrow r).trans (by rw [hrt, ← hrow]))
    simpa using (Coord.A.inj (YCoord.c.inj h')).1
  have hall (k) (hk : matching s (e (.c (.A i k))) ≠ 0) : col i = k := by
    obtain ⟨p, q, hp⟩ := map_A hn he i k
    rw [hp, matching_A] at hk
    obtain ⟨r, rfl⟩ := Finite.surjective_of_injective hinj p
    have h' := e.injective ((hrow r).trans (by rw [hk, ← hp]))
    obtain ⟨rfl, heq⟩ := Coord.A.inj (YCoord.c.inj h')
    exact heq
  exact ⟨hall j h ▸ (hcol i).2, fun k hk => (hall j h).symm.trans (hall k hk)⟩

/-- Two prescribed entries in distinct rows and columns extend to a permutation. -/
private theorem match_two {p q r t : Fin n} (hpr : p ≠ r) (hqt : q ≠ t) :
    ∃ s : Equiv.Perm (Fin n), s p = q ∧ s r = t := by
  let u := Equiv.swap p q
  have hu : u p = q := Equiv.swap_apply_left _ _
  have h : q ≠ u r := by rw [← hu, Ne, u.injective.eq_iff]; exact hpr
  exact ⟨u.trans (Equiv.swap (u r) t), by simp [hu, Equiv.swap_apply_of_ne_of_ne h hqt],
    Equiv.swap_apply_left _ _⟩

/-- Every image of a row is contained in one row or one column. -/
theorem same_row (hn : 4 ≤ n) (he : e ∈ monSymm I) {i j k p q r t : Fin n}
    (h : e (.c (.A i j)) = .c (.A p q)) (h' : e (.c (.A i k)) = .c (.A r t)) :
    p = r ∨ q = t := by
  by_contra! hc
  obtain ⟨s, hs, hs'⟩ := match_two hc.1 hc.2
  have hjk := (matching_unique hn he s i j (by rw [h, matching_A]; exact hs)).2 k
    (by rw [h', matching_A]; exact hs')
  subst k
  exact hc.1 (Coord.A.inj (YCoord.c.inj (h.symm.trans h'))).1

/-- The two matrix coordinates with transposed indices stay paired. If a
different B coordinate occurred, a matching could contain the given A
coordinate and avoid that B coordinate. -/
theorem paired (hn : 4 ≤ n) (he : e ∈ monSymm I) {i j p q : Fin n}
    (h : e (.c (.A i j)) = .c (.A p q)) : e (.c (.B j i)) = .c (.B q p) := by
  obtain ⟨r, t, h'⟩ := map_B hn he i j
  have hall (s : Equiv.Perm (Fin n)) (hs : s p = q) : s r = t := by
    have hx := (matching_unique hn he s i j (by rw [h, matching_A]; exact hs)).1
    rwa [h', matching_B] at hx
  have hrt := hall (Equiv.swap p q) (Equiv.swap_apply_left _ _)
  have hr : r = p := by
    by_contra hr
    obtain ⟨v, hv, hv'⟩ : ∃ v : Fin n, q ≠ v ∧ v ≠ t := by
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      let c : Fin n := ⟨2, by omega⟩
      by_cases ha : q ≠ a ∧ a ≠ t
      · exact ⟨a, ha⟩
      by_cases hb : q ≠ b ∧ b ≠ t
      · exact ⟨b, hb⟩
      exact ⟨c, by simp only [Ne, Fin.ext_iff, a, b, c] at ha hb ⊢; omega⟩
    obtain ⟨s, hp, hs⟩ := match_two (Ne.symm hr) hv
    exact hv' (hs.symm.trans (hall s hp))
  subst r
  rw [Equiv.swap_apply_left] at hrt
  rw [h', hrt]

/-- A line whose points pairwise share a coordinate has a constant projection. -/
private theorem line_cases (f g : Fin n → Fin n)
    (h : ∀ i j, f i = f j ∨ g i = g j) :
    (∀ i j, f i = f j) ∨ ∀ i j, g i = g j := by
  by_cases hf : ∀ i j, f i = f j
  · exact .inl hf
  push Not at hf
  obtain ⟨a, b, hab⟩ := hf
  have hg (i) : g i = g a := by
    rcases h i a with hi | hi
    · exact ((h i b).resolve_left (hi ▸ hab)).trans ((h a b).resolve_left hab).symm
    · exact hi
  exact .inr fun i j => (hg i).trans (hg j).symm

/-- A row and column cannot both have constant first coordinate, since the
row already fills the entire fiber of the first projection. -/
private theorem crossing {f g : Fin n → Fin n → Fin n}
    (hinj : ∀ i j k l, f i j = f k l → g i j = g k l → i = k ∧ j = l)
    {i k : Fin n} (hne : i ≠ k) (hr : ∀ j l, f i j = f i l)
    (j : Fin n) (hc : f i j = f k j) : False := by
  have hi : Function.Injective (g i) := fun a b h => (hinj _ _ _ _ (hr a b) h).2
  obtain ⟨l, hl⟩ := Finite.surjective_of_injective hi (g k j)
  exact hne (hinj i l k j ((hr l j).trans hc) hl).1

/-- In the orientation with constant first coordinate on one row, all
columns have constant second coordinate and all rows have constant first. -/
private theorem grid_direct [Nontrivial (Fin n)] {f g : Fin n → Fin n → Fin n}
    (hinj : ∀ i j k l, f i j = f k l → g i j = g k l → i = k ∧ j = l)
    (hr : ∀ i j l, f i j = f i l ∨ g i j = g i l)
    (hc : ∀ j i k, f i j = f k j ∨ g i j = g k j)
    (a : Fin n) (ha : ∀ j l, f a j = f a l) :
    ∃ s t : Equiv.Perm (Fin n), ∀ i j, f i j = s i ∧ g i j = t j := by
  obtain ⟨b, hb⟩ := exists_ne a
  have hg (j i k) : g i j = g k j :=
    ((line_cases (fun i => f i j) (fun i => g i j) (hc j)).resolve_left
      (fun h => crossing hinj (Ne.symm hb) ha j (h a b))) i k
  have hf (i j l) : f i j = f i l := by
    have ht : ∀ j l, f i j = f i l :=
      (line_cases (f i) (g i) (hr i)).resolve_right (fun h =>
        crossing (f := fun j i => g i j) (g := fun j i => f i j)
          (fun _ _ _ _ h1 h2 => (hinj _ _ _ _ h2 h1).symm)
          (Ne.symm hb) (hg a) i (h a b))
    exact ht j l
  have hs : Function.Injective (fun i => f i a) := fun i k h =>
    (hinj i a k a h (hg a i k)).1
  have ht : Function.Injective (g a) := fun j l h => (hinj a j a l (hf a j l) h).2
  exact ⟨Equiv.ofBijective _ ⟨hs, Finite.surjective_of_injective hs⟩,
    Equiv.ofBijective _ ⟨ht, Finite.surjective_of_injective ht⟩, fun i j => ⟨hf i j a, hg j i a⟩⟩

/-- Transposition is one of the generators of the lattice group. -/
private theorem transpose_mem (n : ℕ) : extendY transC ∈ latticeGroupY n :=
  Subgroup.subset_closure (.inr rfl)

/-- A symmetry acting by row and column permutations on A is in the lattice
group, because the action on B is determined by the matching test. -/
private theorem mem_direct (hn : 4 ≤ n) (he : e ∈ monSymm I)
    (s t : Equiv.Perm (Fin n))
    (h : ∀ i j, e (.c (.A i j)) = .c (.A (s i) (t j))) : e ∈ latticeGroupY n := by
  have heq : e = extendY (rowPermC s) * extendY (colPermC t) := by
    ext m
    cases m with
    | ap => exact fix_a hn he
    | c m =>
      cases m with
      | Bp => exact fix_b hn he
      | A i j => exact h i j
      | B j i => exact paired hn he (h i j)
  rw [heq]
  exact (latticeGroupY n).mul_mem (Subgroup.subset_closure (.inl (.inl ⟨s, rfl⟩)))
    (Subgroup.subset_closure (.inl (.inr ⟨t, rfl⟩)))

/-- Every monomial symmetry of the scheme tangent cone of Y for n ≥ 4
comes from row and column permutations and simultaneous transpose. -/
theorem monSymm_tangentCone_le_latticeGroupY (hn : 4 ≤ n) :
    monSymm I ≤ latticeGroupY n := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  intro e he
  choose f g h using map_A hn he
  have hi : ∀ i j k l, f i j = f k l → g i j = g k l → i = k ∧ j = l := by
    intro i j k l h1 h2
    have hx := e.injective ((h i j).trans (by rw [h1, h2, ← h]))
    exact Coord.A.inj (YCoord.c.inj hx)
  have hr (i j l) := same_row hn he (h i j) (h i l)
  have ht := latticeGroupY_le_monSymm_tangentCone n (transpose_mem n)
  have hc (j i k) : f i j = f k j ∨ g i j = g k j :=
    same_row hn ((monSymm I).mul_mem he ht) (i := j) (j := i) (k := k) (h i j) (h k j)
  let a : Fin n := ⟨0, by omega⟩
  rcases line_cases (f a) (g a) (hr a) with ha | ha
  · obtain ⟨s, t, hs⟩ := grid_direct hi hr hc a ha
    exact mem_direct hn he s t (fun i j => by rw [h, (hs i j).1, (hs i j).2])
  · obtain ⟨s, t, hs⟩ := grid_direct (f := g) (g := f)
      (fun i j k l h1 h2 => hi i j k l h2 h1)
      (fun i j l => (hr i j l).symm) (fun j i k => (hc j i k).symm) a ha
    have ht' := mem_direct hn ((monSymm I).mul_mem ht he) s t (fun i j => by
      rw [Equiv.Perm.mul_apply, h, (hs i j).1, (hs i j).2]
      rfl)
    simpa using (latticeGroupY n).mul_mem ((latticeGroupY n).inv_mem (transpose_mem n)) ht'

end
end UnionCorr.StripCone

namespace UnionCorr.WeylInv
noncomputable section
variable {n : ℕ}

/-- For n ≥ 4 the monomial permutation group of the tangent
cone equals the lattice group. -/
theorem monSymm_tangentCone_eq_latticeGroupY (hn : 4 ≤ n) :
    MonSymm.monSymm (tangentConeIdeal (Yideal n)) = latticeGroupY n :=
  le_antisymm (StripCone.monSymm_tangentCone_le_latticeGroupY hn)
    (latticeGroupY_le_monSymm_tangentCone n)

/-- Taking the tangent cone introduces no further monomial permutations for n ≥ 4. -/
theorem monSymm_Yideal_eq_latticeGroupY (hn : 4 ≤ n) :
    MonSymm.monSymm (Yideal n) = latticeGroupY n :=
  le_antisymm ((MonSymm.monSymm_le_tangentConeIdeal _).trans
    (StripCone.monSymm_tangentCone_le_latticeGroupY hn)) (latticeGroupY_le_monSymm_Yideal n)

/-- The Weyl group relative to the full diagonal subgroup is the semidirect
product of two symmetric groups by the involution exchanging the factors.
This discharges the hypothesis of `tangentWeylEquivOfUpperBound` for n ≥ 4. -/
def tangentWeylEquiv (hn : 4 ≤ n) :
    MonSymm.geometricWeylGroup (MonSymm.diagonalSymm (tangentConeIdeal (Yideal n))) ≃*
      LatticeSemidirect n :=
  tangentWeylEquivOfUpperBound hn (StripCone.monSymm_tangentCone_le_latticeGroupY hn)

/-- Every monomial symmetry preserves the unordered coordinate pairs of the
lattice frame. This proves the upper bound in `frameSymm_lattice_eq_of_upperBound`. -/
theorem frameSymm_lattice_eq (hn : 4 ≤ n) :
    FrameSums.frameSymm (latticeFrame n) (tangentConeIdeal (Yideal n)) = latticeGroupY n :=
  frameSymm_lattice_eq_of_upperBound n (StripCone.monSymm_tangentCone_le_latticeGroupY hn)

/-- The original lattice embedding exhausts the diagonal normalizer quotient. -/
theorem latticeIntoTangentWeyl_surjective (hn : 4 ≤ n) :
    Function.Surjective (latticeIntoTangentWeyl hn) := by
  intro w
  let e := MonSymm.diagonalWeylEquiv (diagonalTCY_separates hn)
  refine ⟨⟨(e w).1, StripCone.monSymm_tangentCone_le_latticeGroupY hn (e w).2⟩, ?_⟩
  exact e.symm_apply_apply w

end
end UnionCorr.WeylInv
