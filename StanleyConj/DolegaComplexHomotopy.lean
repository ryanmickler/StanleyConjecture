import StanleyConj.DolegaComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Contractibility of the relative complex in the category of modules

This file states the contraction of `StanleyConj.DolegaComplex` for the complex (5)–(6) of
`notes/macdonald_cumulants/schur_positivity.md` as an object of Mathlib's category of cochain
complexes. The identity is homotopic to zero, so every additive functor preserves the contraction,
exact or not. The last part applies this over a local ring in which some shift is a unit. There the
partition used for the contraction groups the inputs whose shifts agree in the residue field. The
main theorem uses `StanleyConj.DolegaExactLocal` and does not depend on this file.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Dolega.Complex

universe u v w

variable {R : Type u} [Ring R] {P : Type v} [PartialOrder P] [OrderTop P]
  (A : Diagram.{u,v,w} R P)

/-- The normalized relative complex (5) with its differential (6), as a
nonnegatively graded cochain complex in the category of modules. -/
def relativeComplex : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of R (Cochain A n))
    (fun n => ModuleCat.ofHom (d A n))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext (d_d A)))

/-- The consecutive maps of the bundled complex are the relative differentials. -/
theorem relativeComplex_d (n : ℕ) :
    (relativeComplex A).d n (n+1) = ModuleCat.ofHom (d A n) := by
  simp [relativeComplex]

namespace Cut

variable {A} (K : Cut A)

/-- The single-cut prism gives a homotopy from the identity to zero on the
entire complex, including degree zero, whenever the cut moves the top. -/
def nullHomotopy (ht : K.f ⊤ ≠ ⊤) : Homotopy (𝟙 (relativeComplex A)) 0 := by
  let C := relativeComplex A
  let s (n : ℕ) : C.X (n+1) ⟶ C.X n := ModuleCat.ofHom (K.homotopy n)
  let h (a b : ℕ) : C.X a ⟶ C.X b :=
    if e : a = b+1 then eqToHom (congrArg C.X e) ≫ s b else 0
  have hs (n : ℕ) : h (n+1) n = s n := by simp [h]
  refine { hom := h, zero := fun _ _ he => dite_eq_right fun e => he e.symm, comm := ?_ }
  intro n
  cases n with
  | zero =>
    rw [Homotopy.prevD_zero_cochainComplex, Homotopy.dNext_cochainComplex, add_zero, hs,
      HomologicalComplex.zero_f_apply, add_zero, relativeComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun c => (K.homotopy_d_zero ht c).symm)
  | succ n =>
    rw [Homotopy.prevD_succ_cochainComplex, Homotopy.dNext_cochainComplex, hs, hs,
      HomologicalComplex.zero_f_apply, add_zero, relativeComplex_d, relativeComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun c => (K.contraction ht c).symm.trans (add_comm _ _))

/-- Under the cut hypothesis every cohomology object is zero. -/
theorem acyclic (ht : K.f ⊤ ≠ ⊤) : (relativeComplex A).Acyclic := by
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  simpa only [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero]
    using (K.nullHomotopy ht).homologyMap_eq i

/-- Every additive functor preserves the null-homotopy of the contracted complex. -/
def mapNullHomotopy (ht : K.f ⊤ ≠ ⊤) {V : Type*} [Category* V] [Preadditive V]
    (F : ModuleCat.{max v w} R ⥤ V) [F.Additive] :
    Homotopy (𝟙 ((F.mapHomologicalComplex (.up ℕ)).obj (relativeComplex A))) 0 := by
  have H := F.mapHomotopy (K.nullHomotopy ht)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] at H
  exact H

end Cut

section Local

variable {S ι : Type*} [CommRing S] [IsLocalRing S] (D : Diagram S (Setoid ι)) (u : ι → S)

/-- The partition that groups the inputs whose shifts agree in the residue field of a local ring, as
in §4 of the note. -/
def collisionPartition : Setoid ι := Setoid.ker (IsLocalRing.residue S ∘ u)

/-- Two inputs lie in different blocks of this partition exactly when the difference of their shifts
is a unit. -/
theorem separated_iff_unit (i j : ι) :
    ¬collisionPartition u i j ↔ IsUnit (u i - u j) := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, sub_ne_zero]
  rfl

/-- If one shift is zero and another is a unit, this partition has at least two blocks. -/
theorem collisionPartition_ne_top (hfix : ∃ i, u i = 0) (hoff : ∃ j, IsUnit (u j)) :
    collisionPartition u ≠ ⊤ := by
  obtain ⟨i, hi⟩ := hfix
  obtain ⟨j, hj⟩ := hoff
  have hji := (separated_iff_unit u j i).mpr (by rwa [hi, sub_zero])
  intro e
  rw [e] at hji
  exact hji trivial

/-- Suppose that a refinement map is an isomorphism whenever every pair it separates has a unit as
difference of shifts. Then the maps to the common refinements with this partition are isomorphisms.
-/
theorem invertibleAt_collisionPartition
    (hres : ∀ ⦃π τ : Setoid ι⦄ (h : τ ≤ π),
      (∀ i j, π i j → ¬τ i j → IsUnit (u i - u j)) → Function.Bijective (D.res h)) :
    InvertibleAt D (collisionPartition u) := by
  intro π
  apply hres
  intro i j hij hsplit
  exact (separated_iff_unit u i j).mp fun e => hsplit ⟨hij, e⟩

/-- The contraction of §4 over a local ring in which one shift is zero and another is a unit. The
hypothesis on the refinement maps is the local isomorphism of §3. Other shifts may coincide. -/
def nullHomotopy_of_unit_shift (hfix : ∃ i, u i = 0) (hoff : ∃ j, IsUnit (u j))
    (hres : ∀ ⦃π τ : Setoid ι⦄ (h : τ ≤ π),
      (∀ i j, π i j → ¬τ i j → IsUnit (u i - u j)) → Function.Bijective (D.res h)) :
    Homotopy (𝟙 (relativeComplex D)) 0 :=
  let h := invertibleAt_collisionPartition D u hres
  (singleCut D _ h).nullHomotopy
    (singleCut_moves_top D _ (collisionPartition_ne_top u hfix hoff) h)

end Local

end Dolega.Complex
