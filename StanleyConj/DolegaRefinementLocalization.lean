import StanleyConj.DolegaRefinement
import Mathlib.Basic.Finite.Prod

/-!
# Local isomorphisms between the algebras of allocations

This file proves the local isomorphism in §3 of `notes/macdonald_cumulants/schur_positivity.md`. Let
τ refine π, and invert the differences of the shifts of all pairs of inputs that lie in one block of
π and in different blocks of τ. Then the refinement map from the algebra of π to the algebra of τ
becomes an isomorphism. Inputs that stay in one block may have equal shifts.

The proof uses one property of the finest partition: each horizontal coordinate differs from the
shift of its input by a nilpotent. If a prime contains the relations of two labellings, the shifts
assigned to each label agree modulo the prime. Two different allocations for τ that merge to the
same allocation for π are therefore separated once the differences are inverted. This gives a
polynomial that is a nonzero scalar on one of them and zero on the others.
-/

open MvPolynomial
open Equiv (Perm)

namespace Dolega.Refinement
noncomputable section

variable {I L S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
variable {c : L → I} {z : L × Fin 2 → R} {u : I → S}
variable {π τ : Setoid I} {M : Submonoid S}

/-- Each horizontal coordinate of the reference algebra differs from the shift of its input by a
nilpotent. There is no condition on the vertical coordinates. -/
def Supported (u : I → S) (c : L → I) (z : L × Fin 2 → R) : Prop :=
  ∀ l, IsNilpotent (z (l, 0) - algebraMap S R (u (c l)))

/-- The set M contains the difference of the shifts of every two inputs that lie in one block of π
and in different blocks of τ. -/
def Separates (u : I → S) (M : Submonoid S) (π τ : Setoid I) : Prop :=
  ∀ i j, π.r i j → ¬ τ.r i j → u i - u j ∈ M

/-- A prime containing a finite intersection contains one of its terms. -/
private theorem exists_le_prime {A D : Type*} [CommRing A] [Finite D]
    (F : D → Ideal A) {P : Ideal A} (hp : P.IsPrime) (h : (⨅ i, F i) ≤ P) :
    ∃ i, F i ≤ P := by
  classical
  let := Fintype.ofFinite D
  have e : Finset.univ.inf F ≤ P := by simpa [Finset.inf_eq_iInf] using h
  obtain ⟨i, _, hi⟩ := hp.inf_le'.mp e
  exact ⟨i, hi⟩

/-- A prime that contains the kernel of the evaluation at g contains x_l minus the shift assigned to
l by g, for every label l. -/
private theorem Supported.mem_prime (hz : Supported u c z) {P : Ideal (Plane S L)}
    (hp : P.IsPrime) (g : Perm L) (hg : RingHom.ker (value S z g).toRingHom ≤ P)
    (l : L) : X (l, (0 : Fin 2)) - C (u (c (g l))) ∈ P := by
  obtain ⟨n, hn⟩ := hz (g l)
  apply hp.mem_of_pow_mem n
  apply hg
  change value S z g _ = 0
  simpa only [map_pow, map_sub, value, aeval_X, aeval_C] using hn

variable [Finite L]

/-- For a given allocation for τ there is a polynomial that equals an element of M on it and is zero
on every other allocation for τ that merges to the same allocation for π. -/
theorem exists_selector (hz : Supported u c z) (h : τ ≤ π) (hs : Separates u M π τ)
    (a : Allocation c τ) :
    ∃ (s : M) (p : Plane S L),
      (∀ g, alloc c τ g = a → value S z g p = algebraMap S R s.val) ∧
      ∀ g, alloc c π g = coarsen h a → alloc c τ g ≠ a → value S z g p = 0 := by
  let U := {g : Perm L // alloc c τ g = a}
  let V := {g : Perm L // alloc c π g = coarsen h a ∧ alloc c τ g ≠ a}
  let A : U → Ideal (Plane S L) := fun g => RingHom.ker (value S z g.val).toRingHom
  let B : V → Ideal (Plane S L) := fun g => RingHom.ker (value S z g.val).toRingHom
  let J := (⨅ g, A g) ⊔ ⨅ g, B g
  have hm : ∃ s : M, (C s.val : Plane S L) ∈ J := by
    by_contra! hn
    have hd : Disjoint (J : Set (Plane S L)) (↑(M.map (C (σ := L × Fin 2))) : Set (Plane S L)) := by
      rw [Set.disjoint_left]
      rintro _ hx ⟨s, hms, rfl⟩
      exact hn ⟨s, hms⟩ hx
    obtain ⟨P, hp, hle, hd'⟩ := J.exists_le_prime_disjoint _ hd
    obtain ⟨g, hg⟩ := exists_le_prime A hp (le_sup_left.trans hle)
    obtain ⟨d, hd⟩ := exists_le_prime B hp (le_sup_right.trans hle)
    have hc : alloc c π g.val = alloc c π d.val :=
      (congrArg (coarsen h) g.property).trans d.property.1.symm
    apply d.property.2
    refine Eq.trans (Eq.symm (alloc_eq_iff.mpr ?_)) g.property
    intro l
    by_contra he
    have hm := hs _ _ (alloc_eq_iff.mp hc l) he
    have heq := P.sub_mem (hz.mem_prime hp _ hd l) (hz.mem_prime hp _ hg l)
    rw [sub_sub_sub_cancel_left, ← map_sub] at heq
    exact Set.disjoint_left.mp hd' heq ⟨_, hm, rfl⟩
  obtain ⟨s, hs'⟩ := hm
  obtain ⟨q, hq, p, hp, e⟩ := Submodule.mem_sup.mp hs'
  refine ⟨s, p, ?_, ?_⟩
  · intro g hg
    have hq' : value S z g q = 0 := (iInf_le A ⟨g, hg⟩) hq
    have he := congrArg (value S z g) e
    rw [map_add, hq', zero_add] at he
    exact he.trans ((value S z g).commutes s.val)
  · intro g hg hne
    exact (iInf_le B ⟨g, hg, hne⟩) hp

/-- Some element of M multiplies the algebra of τ into the algebra of π. -/
theorem exists_common_denominator (hz : Supported u c z) (h : τ ≤ π)
    (hs : Separates u M π τ) :
    ∃ s : M, ∀ f : sections S z c τ, s.val • f.val ∈ sections S z c π := by
  classical
  let := Fintype.ofFinite (Allocation c τ)
  choose d q hq hq' using exists_selector hz h hs
  let s := ∏ a, d a
  have hd (a : Allocation c τ) : ∃ r : M, s = d a * r :=
    ⟨∏ b ∈ Finset.univ.erase a, d b, (Finset.mul_prod_erase _ d (Finset.mem_univ a)).symm⟩
  choose r hr using hd
  refine ⟨s, fun f b => ?_⟩
  choose p hp using f.property
  let U := Finset.univ.filter (fun a => coarsen h a = b)
  refine ⟨∑ a ∈ U, q a * C (r a).val * p a, ?_⟩
  intro g hg
  let a := alloc c τ g
  have ha : a ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
  rw [map_sum, Finset.sum_eq_single_of_mem a ha]
  · change s.val • f.val g = _
    rw [hp a g rfl, hr a, Submonoid.coe_mul, Algebra.smul_def, map_mul,
      map_mul, map_mul, hq a g rfl]
    exact congrArg (· * value S z g (p a)) (congrArg (algebraMap S R (d a).val * ·)
      ((value S z g).commutes (r a).val).symm)
  · intro i hi hne
    have hi' := (Finset.mem_filter.mp hi).2
    rw [map_mul, map_mul, hq' i g (hg.trans hi'.symm) (Ne.symm hne), zero_mul, zero_mul]

/-- A linear map whose cokernel is killed by an element of M is surjective after localization at M.
-/
private theorem surjective_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module S A] [Module S B] (f : A →ₗ[S] B)
    (hd : ∃ s : M, ∀ b, ∃ a, f a = s.val • b) :
    Function.Surjective (LocalizedModule.map M f) := by
  obtain ⟨s, hs⟩ := hd
  intro y
  induction y using LocalizedModule.induction_on with
  | h b t =>
    obtain ⟨a, ha⟩ := hs b
    refine ⟨LocalizedModule.mk a (s * t), ?_⟩
    rw [LocalizedModule.map_mk, ha]
    exact LocalizedModule.mk_cancel_common_left s t b

/-- The refinement map between the algebras of functions is bijective after localization at M. -/
theorem restrict_localized_bijective (hz : Supported u c z) (h : τ ≤ π)
    (hs : Separates u M π τ) :
    Function.Bijective (LocalizedModule.map M (restrict S c z h).toLinearMap) := by
  obtain ⟨s, hs'⟩ := exists_common_denominator hz h hs
  exact ⟨LocalizedModule.map_injective _ _ (restrict_injective S c z h),
    surjective_map _ ⟨s, fun b => ⟨⟨_, hs' b⟩, rfl⟩⟩⟩

variable {J : Ideals S c π} {K : Ideals S c τ}

/-- The refinement map between the products of quotients is bijective after localization at M. -/
theorem refinement_localized_bijective (hJ : Presents z J) (hK : Presents z K)
    (hz : Supported u c z) (h : τ ≤ π) (hs : Separates u M π τ) :
    Function.Bijective (LocalizedModule.map M (refinement hJ hK h).toLinearMap) := by
  obtain ⟨s, hs'⟩ := exists_common_denominator hz h hs
  constructor
  · apply LocalizedModule.map_injective
    intro a b e
    apply hJ.bijective.1
    apply restrict_injective S c z h
    rw [← refinement_realize hJ hK, ← refinement_realize hJ hK]
    exact congrArg hK.realize e
  · apply surjective_map
    refine ⟨s, fun b => ?_⟩
    obtain ⟨a, ha⟩ := hJ.bijective.2 ⟨_, hs' (hK.realize b)⟩
    refine ⟨a, hK.bijective.1 ?_⟩
    change hK.realize (refinement hJ hK h a) = _
    rw [refinement_realize, ha, map_smul]
    rfl

/-- If M contains the differences of the shifts of all inputs in different blocks of θ, it separates
every π from its common refinement with θ. -/
theorem separates_inf {θ : Setoid I} (hs : ∀ i j, ¬ θ.r i j → u i - u j ∈ M)
    (π : Setoid I) : Separates u M π (π ⊓ θ) := by
  intro i j hij hne
  exact hs i j (fun e => hne ⟨hij, e⟩)

/-- The case of a division of the inputs into two groups. Only the differences between the two
groups are inverted. -/
theorem single_cut {χ : I → Bool} (hJ : Presents z J)
    {U : Ideals S c (π ⊓ Setoid.ker χ)} (hU : Presents z U)
    (hz : Supported u c z) (hs : ∀ i j, χ i ≠ χ j → u i - u j ∈ M) :
    Function.Bijective (LocalizedModule.map M (refinement hJ hU inf_le_left).toLinearMap) :=
  refinement_localized_bijective hJ hU hz inf_le_left (separates_inf hs π)

/-- The partition of the inputs that groups those whose shifts agree modulo the prime P, or
equivalently in its residue field. -/
def collision (u : I → S) (P : Ideal S) : Setoid I :=
  Setoid.ker (fun i => Ideal.Quotient.mk P (u i))

/-- At every prime P, the map from the algebra of π to that of its common refinement with
`collision u P` is an isomorphism. -/
theorem atPrime (P : Ideal S) [P.IsPrime] (hJ : Presents z J)
    {U : Ideals S c (π ⊓ collision u P)} (hU : Presents z U) (hz : Supported u c z) :
    Function.Bijective (LocalizedModule.map P.primeCompl
      (refinement hJ hU inf_le_left).toLinearMap) := by
  apply refinement_localized_bijective hJ hU hz inf_le_left
  apply separates_inf
  intro i j h
  change u i - u j ∉ P
  exact fun e => h (Ideal.Quotient.eq.mpr e)

open Algebra in
/-- The localized refinement map as an isomorphism of algebras, for any choice of the localizations.
-/
def localizedEquiv (hJ : Presents z J) (hK : Presents z K)
    (hz : Supported u c z) (h : τ ≤ π) (hs : Separates u M π τ)
    (T A B : Type*) [CommRing T] [CommRing A] [CommRing B]
    [Algebra S T] [IsLocalization M T]
    [Algebra S A] [Algebra (Product J) A] [IsScalarTower S (Product J) A]
    [IsLocalization (algebraMapSubmonoid (Product J) M) A]
    [Algebra S B] [Algebra (Product K) B] [IsScalarTower S (Product K) B]
    [IsLocalization (algebraMapSubmonoid (Product K) M) B]
    [Algebra T A] [Algebra T B] [IsScalarTower S T A] [IsScalarTower S T B] :
    A ≃ₐ[T] B :=
  AlgEquiv.ofBijective (IsLocalization.mapₐ M T A B (refinement hJ hK h)) (by
    change Function.Bijective (IsLocalization.mapₐ M T A B (refinement hJ hK h)).toLinearMap
    rw [← IsLocalization.mapExtendScalars_eq_toLinearMap_mapₐ]
    exact (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
      (IsScalarTower.toAlgHom S (Product J) A).toLinearMap
      (IsScalarTower.toAlgHom S (Product K) B).toLinearMap).mpr
      (refinement_localized_bijective hJ hK hz h hs))

end
end Dolega.Refinement
