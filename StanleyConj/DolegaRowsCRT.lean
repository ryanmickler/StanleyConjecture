import StanleyConj.DolegaRowsBasis
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Splitting the moving ideal

Suppose that the inputs are divided into groups, and that the difference of the shifts of any two
inputs in different groups is invertible. Then the plane scheme of the ideal (2) in §2 of
`notes/macdonald_cumulants/schur_positivity.md` is the disjoint union of the schemes of the groups.
This file proves it by applying the Chinese remainder theorem in every row. Shifts inside one group
may coincide.
-/

noncomputable section

namespace Dolega.Rows

open Polynomial Polynomial.Bivariate

variable {ι κ : Type*} {R S : Type*} [CommRing R] [CommRing S]
variable (lam : ι → YoungDiagram) {A B : Finset ι} {u : ι → R}

/-- If the shifts of A and B have invertible differences, the row polynomials of A and B are
coprime. Shifts inside A or inside B may coincide. -/
theorem isCoprime_rowPoly (h : ∀ i ∈ A, ∀ j ∈ B, IsUnit (u i - u j)) (k : ℕ) :
    IsCoprime (rowPoly lam A u k) (rowPoly lam B u k) := by
  refine IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j hj => ?_
  exact (isCoprime_X_sub_C_of_isUnit_sub (h i hi j hj)).pow

/-- If the shifts of A and B have invertible differences, their plane ideals are comaximal. The
generators of the bottom rows already show this. -/
theorem isCoprime_movingIdeal (h : ∀ i ∈ A, ∀ j ∈ B, IsUnit (u i - u j)) :
    IsCoprime (movingIdeal lam A u) (movingIdeal lam B u) := by
  let f : R[X] →+* MvPolynomial (Fin 2) R := (equivMvPolynomial R).toRingHom.comp C
  have hf (D : Finset ι) : f (rowPoly lam D u 0) ∈ movingIdeal lam D u := by
    have he : f (rowPoly lam D u 0) = generator lam D u 0 := by
      apply (equivMvPolynomial R).symm.injective
      rw [generator_as_rows, pow_zero, mul_one]
      exact (equivMvPolynomial R).symm_apply_apply _
    rw [he]
    exact Ideal.subset_span ⟨0, rfl⟩
  obtain ⟨p, q, hpq⟩ := (isCoprime_rowPoly lam h 0).map f
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨_, Ideal.mul_mem_left _ p (hf A), _, Ideal.mul_mem_left _ q (hf B), hpq⟩

variable {G : κ → Finset ι}

/-- Every difference between shifts in distinct groups is a unit. This condition
allows arbitrary coincidences among the shifts of any single group. -/
def Separated (G : κ → Finset ι) (u : ι → R) : Prop :=
  ∀ ⦃a b⦄, a ≠ b → ∀ i ∈ G a, ∀ j ∈ G b, IsUnit (u i - u j)

/-- Separated groups have pairwise comaximal ideals in the plane. -/
theorem pairwise_movingIdeal (h : Separated G u) :
    Pairwise fun a b => IsCoprime (movingIdeal lam (G a) u) (movingIdeal lam (G b) u) :=
  fun _ _ hab => isCoprime_movingIdeal lam (h hab)

section Partition

variable [DecidableEq ι]

/-- If the shifts of disjoint sets A and B have invertible differences, the ideal of their union is
the intersection of their ideals. -/
theorem movingIdeal_union (hd : Disjoint A B)
    (h : ∀ i ∈ A, ∀ j ∈ B, IsUnit (u i - u j)) :
    movingIdeal lam (A ∪ B) u = movingIdeal lam A u ⊓ movingIdeal lam B u := by
  refine le_antisymm
    (le_inf (movingIdeal_le_of_subset lam _ u Finset.subset_union_left)
      (movingIdeal_le_of_subset lam _ u Finset.subset_union_right)) ?_
  intro p hp
  rw [Ideal.mem_inf, mem_movingIdeal_iff, mem_movingIdeal_iff] at hp
  rw [mem_movingIdeal_iff]
  intro k
  rw [rowPoly, Finset.prod_union hd]
  exact (isCoprime_rowPoly lam h k).mul_dvd (hp.1 k) (hp.2 k)

variable [Fintype κ]

/-- For a partition of B into groups, the row factors multiply, with no
condition on the shifts. -/
theorem rowPoly_eq_prod (hB : B = Finset.univ.biUnion G)
    (hd : Pairwise fun a b => Disjoint (G a) (G b)) (u : ι → R) (k : ℕ) :
    rowPoly lam B u k = ∏ a, rowPoly lam (G a) u k := by
  rw [hB, rowPoly, Finset.prod_biUnion (hd.set_pairwise _)]
  rfl

/-- For a separated partition the whole ideal equals the intersection of
the group ideals. In each row, divisibility by every factor implies
divisibility by their product because the factors are pairwise coprime. -/
theorem movingIdeal_eq_iInf (hB : B = Finset.univ.biUnion G)
    (hd : Pairwise fun a b => Disjoint (G a) (G b)) (h : Separated G u) :
    movingIdeal lam B u = ⨅ a, movingIdeal lam (G a) u := by
  apply le_antisymm
  · refine le_iInf fun a => movingIdeal_le_of_subset lam B u ?_
    rw [hB]
    exact Finset.subset_biUnion_of_mem G (Finset.mem_univ a)
  · intro p hp
    rw [Ideal.mem_iInf] at hp
    rw [mem_movingIdeal_iff]
    intro k
    rw [rowPoly_eq_prod lam hB hd u k]
    exact Fintype.prod_dvd_of_coprime (fun _ _ hab => isCoprime_rowPoly lam (h hab) k)
      (fun a => (mem_movingIdeal_iff lam (G a) u p).mp (hp a) k)

/-- The Chinese remainder isomorphism of §2, for a finite partition of B into groups whose shifts
have invertible differences. -/
def crt (hB : B = Finset.univ.biUnion G) (hd : Pairwise fun a b => Disjoint (G a) (G b))
    (h : Separated G u) :
    PlaneQuotient lam B u ≃ₐ[R] ((a : κ) → PlaneQuotient lam (G a) u) where
  toRingEquiv := (Ideal.quotEquivOfEq (movingIdeal_eq_iInf lam hB hd h)).trans
    (Ideal.quotientInfRingEquivPiQuotient _ (pairwise_movingIdeal lam h))
  commutes' _ := rfl

/-- Each component is restriction along the corresponding ideal inclusion. -/
theorem crt_mk (hB : B = Finset.univ.biUnion G)
    (hd : Pairwise fun a b => Disjoint (G a) (G b)) (h : Separated G u)
    (p : MvPolynomial (Fin 2) R) (a : κ) :
    crt lam hB hd h (Ideal.Quotient.mk _ p) a =
      Ideal.Quotient.mk (movingIdeal lam (G a) u) p := rfl

/-- The components of the isomorphism are the maps of quotients induced by the inclusions of ideals.
-/
theorem crt_apply (hB : B = Finset.univ.biUnion G)
    (hd : Pairwise fun a b => Disjoint (G a) (G b)) (h : Separated G u)
    (z : PlaneQuotient lam B u) (a : κ) :
    crt lam hB hd h z a = Ideal.Quotient.factorₐ R
      (movingIdeal_le_of_subset lam B u (A := G a)
        (hB.symm ▸ Finset.subset_biUnion_of_mem G (Finset.mem_univ a))) z := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

end Partition

variable [Fintype κ] [DecidableEq κ]

/-- The product of the differences of the shifts over all pairs of inputs in different groups.
Differences inside a group do not occur. -/
def crossProduct (G : κ → Finset ι) (u : ι → R) : R :=
  ∏ a, ∏ b ∈ Finset.univ.erase a, ∏ i ∈ G a, ∏ j ∈ G b, (u i - u j)

/-- Every difference of shifts from different groups divides the product. -/
theorem cross_dvd {a b : κ} (hab : a ≠ b) {i j : ι} (hi : i ∈ G a) (hj : j ∈ G b) :
    u i - u j ∣ crossProduct G u := by
  unfold crossProduct
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ a))
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr
    ⟨hab.symm, Finset.mem_univ b⟩))
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hi)
  exact Finset.dvd_prod_of_mem _ hj

/-- If a ring map sends the product to a unit, the images of the shifts in different groups have
invertible differences. -/
theorem separated_of_isUnit (φ : R →+* S) (h : IsUnit (φ (crossProduct G u))) :
    Separated G (φ ∘ u) := by
  intro a b hab i hi j hj
  simp only [Function.comp_apply, ← map_sub]
  exact isUnit_of_dvd_unit (map_dvd φ (cross_dvd hab hi hj)) h

variable [DecidableEq ι]

/-- After inverting the product of the differences, the plane scheme of the family is the disjoint
union of the schemes of the groups. -/
def localizedCRT (hB : B = Finset.univ.biUnion G)
    (hd : Pairwise fun a b => Disjoint (G a) (G b)) (u : ι → R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.Away (crossProduct G u) S] :
    PlaneQuotient lam B (algebraMap R S ∘ u) ≃ₐ[S]
      ((a : κ) → PlaneQuotient lam (G a) (algebraMap R S ∘ u)) :=
  crt lam hB hd (separated_of_isUnit (algebraMap R S) (IsLocalization.Away.algebraMap_isUnit _))

/-- The same isomorphism for the extended ideals, over any ring where the product of the differences
is a unit. -/
def mapCRT (hB : B = Finset.univ.biUnion G)
    (hd : Pairwise fun a b => Disjoint (G a) (G b))
    (φ : R →+* S) (h : IsUnit (φ (crossProduct G u))) :
    (MvPolynomial (Fin 2) S ⧸ Ideal.map (MvPolynomial.map φ) (movingIdeal lam B u)) ≃ₐ[S]
      ((a : κ) → MvPolynomial (Fin 2) S ⧸ Ideal.map (MvPolynomial.map φ) (movingIdeal lam (G a) u)) :=
  (Ideal.quotientEquivAlgOfEq S (map_movingIdeal lam B u φ)).trans <|
    (crt lam hB hd (separated_of_isUnit φ h)).trans <|
      AlgEquiv.piCongrRight fun a =>
        Ideal.quotientEquivAlgOfEq S (map_movingIdeal lam (G a) u φ).symm

/-- The isomorphism for the extended ideals sends a plane polynomial to its classes modulo the
ideals of the groups. -/
theorem mapCRT_mk (hB : B = Finset.univ.biUnion G)
    (hd : Pairwise fun a b => Disjoint (G a) (G b))
    (φ : R →+* S) (h : IsUnit (φ (crossProduct G u)))
    (p : MvPolynomial (Fin 2) S) (a : κ) :
    mapCRT lam hB hd φ h (Ideal.Quotient.mk _ p) a =
      Ideal.Quotient.mk (Ideal.map (MvPolynomial.map φ) (movingIdeal lam (G a) u)) p := rfl

end Dolega.Rows
