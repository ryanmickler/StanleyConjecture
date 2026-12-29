import StanleyConj.DolegaRefinementLocalization
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Descent from the open set of distinct shifts

This file isolates the geometric fact about ordered covers that the proof needs over the open set
where the shifts of all inputs are different (§3 of
`notes/macdonald_cumulants/schur_positivity.md`). `DisjointComparison` has two parts. Every prime of
the algebra of an allocation lies on the component of some compatible labelling, and at every prime
of such a component the two ideals become equal in the local ring. It follows that the relations of
an allocation are the ones that hold for all compatible labellings. Flatness then extends this to
the whole base.

For two groups of labels the geometric fact is Haiman, *Hilbert schemes, polygraphs, and the
Macdonald positivity conjecture*, arXiv:math/0010246v2, Lemma 3.3.1, pp. 9–10,
https://arxiv.org/pdf/math/0010246v2#page=9.
-/

open MvPolynomial
open Equiv (Perm)

namespace Dolega.Refinement
noncomputable section

variable {S L I R : Type*} [CommRing S] [CommRing R] [Algebra S R]
variable {c : L → I} {π : Setoid I} {z : L × Fin 2 → R}
variable {J : Ideals S c π} {M : Submonoid S}

/-- The ideal of the component with labelling g, the kernel of the evaluation at g. -/
def component (S : Type*) [CommRing S] [Algebra S R] (z : L × Fin 2 → R)
    (g : Perm L) : Ideal (Plane S L) := RingHom.ker (value S z g).toRingHom

/-- The comparison of the ordered covers where the elements of M are invertible. For every
allocation, each prime that contains its ideal contains the ideal of the component of some
compatible labelling. At every prime that contains the ideal of such a component, the two ideals
generate the same ideal of the local ring. -/
def DisjointComparison (M : Submonoid S) (z : L × Fin 2 → R) (J : Ideals S c π) : Prop :=
  ∀ (a : Allocation c π) (P : Ideal (Plane S L)) (_ : P.IsPrime),
    (∀ s : M, C s.val ∉ P) →
    (J a ≤ P → ∃ g, alloc c π g = a ∧ component S z g ≤ P) ∧
    ∀ g, alloc c π g = a → component S z g ≤ P →
      (J a).map (algebraMap _ (Localization.AtPrime P)) =
        (component S z g).map (algebraMap _ (Localization.AtPrime P))

/-- If a polynomial belongs to an ideal at every prime that avoids M, some element of M times the
polynomial belongs to the ideal. -/
private theorem clear_at_primes (M : Submonoid S) (A : Ideal (Plane S L)) (p : Plane S L)
    (h : ∀ (P : Ideal (Plane S L)) (_ : P.IsPrime), (∀ s : M, C s.val ∉ P) → A ≤ P →
      algebraMap _ (Localization.AtPrime P) p ∈ A.map (algebraMap _ (Localization.AtPrime P))) :
    ∃ s : M, C s.val * p ∈ A := by
  by_contra! hne
  let B := A.colon {p}
  have hd : Disjoint (B : Set (Plane S L)) (↑(M.map (C (σ := L × Fin 2))) : Set (Plane S L)) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨s, hs, rfl⟩
    exact hne ⟨s, hs⟩ (Submodule.mem_colon_singleton.mp hx)
  obtain ⟨P, hp, hb, hdis⟩ := B.exists_le_prime_disjoint _ hd
  have ha : A ≤ P := fun x hx => hb (Submodule.mem_colon_singleton.mpr (A.mul_mem_right p hx))
  have hr := h P hp (fun s e => Set.disjoint_left.mp hdis e ⟨_, s.property, rfl⟩) ha
  obtain ⟨t, ht, htp⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl _ A p).mp hr
  exact ht (hb (Submodule.mem_colon_singleton.mpr htp))

/-- The comparison implies `PresentsOn`. The algebras may have nilpotent elements, and no flatness
is needed. -/
theorem DisjointComparison.presentsOn (h : DisjointComparison M z J) : PresentsOn M z J := by
  intro a p
  rw [← LocalizedModule.zero_mk (1 : M), LocalizedModule.mk_eq]
  simp only [one_smul, smul_zero, Submonoid.smul_def]
  constructor
  · rintro ⟨s, hs⟩ g hg
    have hsp : C s.val * p ∈ J a := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_mul]
      exact (show algebraMap S (Plane S L ⧸ J a) s.val * Ideal.Quotient.mk (J a) p = 0 by
        rw [← Algebra.smul_def]; exact hs)
    obtain ⟨t, ht⟩ := clear_at_primes M (component S z g) (C s.val * p)
      (fun P hp hd he => by
        rw [← (h a P hp hd).2 g hg he]
        exact Ideal.mem_map_of_mem _ hsp)
    rw [← LocalizedModule.zero_mk (1 : M), LocalizedModule.mk_eq]
    refine ⟨t * s, ?_⟩
    change value S z g (C t.val * (C s.val * p)) = 0 at ht
    simpa only [one_smul, smul_zero, Submonoid.smul_def, Submonoid.coe_mul,
      Algebra.smul_def, map_mul, mul_assoc, value, aeval_C] using ht
  · intro hall
    obtain ⟨s, hs⟩ := clear_at_primes M (J a) p (by
      intro P hp hd ha
      obtain ⟨g, hg, hge⟩ := (h a P hp hd).1 ha
      rw [(h a P hp hd).2 g hg hge,
        IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl]
      have hval := hall g hg
      rw [← LocalizedModule.zero_mk (1 : M), LocalizedModule.mk_eq] at hval
      obtain ⟨t, ht⟩ := hval
      refine ⟨C t.val, hd t, ?_⟩
      change value S z g (C t.val * p) = 0
      simpa only [one_smul, smul_zero, Submonoid.smul_def, Algebra.smul_def, map_mul,
        value, aeval_C] using ht)
    refine ⟨s, ?_⟩
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr hs
    rw [map_mul] at he
    exact (Algebra.smul_def s.val (Ideal.Quotient.mk (J a) p)).trans he

/-- Two ideals that agree after a localization agree in the local ring of every prime that contains
none of the inverted elements. -/
private theorem map_atPrime_eq {A : Type*} [CommRing A] {U V P : Ideal A} [P.IsPrime]
    {T : Submonoid A} (ht : T ≤ P.primeCompl)
    (he : U.map (algebraMap A (Localization T)) = V.map (algebraMap A (Localization T))) :
    U.map (algebraMap A (Localization.AtPrime P)) =
      V.map (algebraMap A (Localization.AtPrime P)) := by
  have hu : ∀ t : T, IsUnit (algebraMap A (Localization.AtPrime P) t.val) :=
    fun t => IsLocalization.map_units _ (⟨t.val, ht t.property⟩ : P.primeCompl)
  let l : Localization T →+* Localization.AtPrime P := IsLocalization.lift hu
  have hl : l.comp (algebraMap A (Localization T)) = algebraMap A (Localization.AtPrime P) :=
    IsLocalization.lift_comp hu
  simpa only [Ideal.map_map, hl] using congrArg (Ideal.map l) he

/-- The comparison follows from equalities of ideals on open sets, one for each labelling, if these
open sets cover the primes of the allocation and each contains the component of its labelling. For
two blocks one can take the principal open sets of `UnionCorr.Isospectral.orderedBlockDenominator`.
-/
theorem DisjointComparison.of_opens (T : Perm L → Submonoid (Plane S L))
    (he : ∀ g, (J (alloc c π g)).map (algebraMap _ (Localization (T g))) =
      (component S z g).map (algebraMap _ (Localization (T g))))
    (cover : ∀ (a : Allocation c π) (P : Ideal (Plane S L)) (_ : P.IsPrime),
      (∀ s : M, C s.val ∉ P) → J a ≤ P → ∃ g, alloc c π g = a ∧ T g ≤ P.primeCompl)
    (units : ∀ g (P : Ideal (Plane S L)) (_ : P.IsPrime), (∀ s : M, C s.val ∉ P) →
      component S z g ≤ P → T g ≤ P.primeCompl) : DisjointComparison M z J := by
  intro a P hp hd
  constructor
  · intro ha
    obtain ⟨g, hg, ht⟩ := cover a P hp hd ha
    refine ⟨g, hg, ?_⟩
    subst a
    intro x hx
    have hx' := Ideal.mem_map_of_mem (algebraMap _ (Localization (T g))) hx
    rw [← he g, IsLocalization.algebraMap_mem_map_algebraMap_iff (T g)] at hx'
    obtain ⟨s, hs, hsx⟩ := hx'
    exact (hp.mem_or_mem (ha hsx)).resolve_left (ht hs)
  · intro g hg hle
    subst a
    exact map_atPrime_eq (units g P hp hd hle) (he g)

/-- For torsion-free algebras over a domain, the comparison over a dense open set implies `Presents`
over the whole base. -/
theorem DisjointComparison.descend [IsDomain S] [Module.IsTorsionFree S R]
    [∀ a, Module.IsTorsionFree S (Plane S L ⧸ J a)]
    (h : DisjointComparison M z J) (hm : (0 : S) ∉ M) : Presents z J :=
  h.presentsOn.descend hm

end
end Dolega.Refinement
