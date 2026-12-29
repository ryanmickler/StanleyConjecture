import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.GroupTheory.Perm.Basic

/-!
# The algebras of allocations and their refinement maps

This file constructs the algebras (3) of `notes/macdonald_cumulants/schur_positivity.md` and the
maps between them. Partitions of the inputs are setoids, and τ ≤ π means that τ refines π, so the
maps go from π to τ.

Fix a reference assignment `c : L → I` of the labels to the inputs. An allocation of the labels to
the blocks of π is obtained by permuting the labels and then merging the inputs in each block. Let R
be the algebra of the reference assignment for the finest partition, a tensor product over the
inputs, with its labelled plane coordinates z.

The algebra for π is realized inside the functions from permutations to R. A function belongs to it
if on each allocation it is the evaluation of a single polynomial in the permuted coordinates. The
refinement maps are then inclusions, so they compose strictly and commute with the symmetric group.

`Presents` says that a family of ideals, one for each allocation, consists of exactly the relations
that hold for all compatible labellings. For torsion-free algebras it is enough to check this after
inverting the differences of the shifts. The algebras may have nilpotent elements.
-/

open MvPolynomial
open Equiv (Perm)

namespace Dolega.Refinement
noncomputable section

variable {I L S R : Type*} [CommRing S] [CommRing R] [Algebra S R]

/-- Plane polynomials with one pair of coordinates per label. -/
abbrev Plane (S L : Type*) [CommRing S] := MvPolynomial (L × Fin 2) S

/-- The allocations of the labels to the blocks of π. Each is obtained by permuting the labels,
applying the reference assignment `c` and merging the inputs of each block. An empty input receives
no label. -/
abbrev Allocation (c : L → I) (π : Setoid I) :=
  Set.range (fun g : Perm L => fun l => Quotient.mk π (c (g l)))

/-- The allocation that sends the label l to the block of the input `c (g l)`. -/
def alloc (c : L → I) (π : Setoid I) (g : Perm L) : Allocation c π :=
  ⟨_, g, rfl⟩

variable {c : L → I} {π τ ρ : Setoid I}

/-- Two permutations give the same allocation exactly when they assign every label to inputs in the
same block. -/
theorem alloc_eq_iff {g h : Perm L} :
    alloc c π g = alloc c π h ↔ ∀ l, π.r (c (g l)) (c (h l)) := by
  constructor
  · intro e l
    exact Quotient.exact (congrFun (congrArg Subtype.val e) l)
  · exact fun e => Subtype.ext (funext fun l => Quotient.sound (e l))

/-- Merging blocks turns an allocation for the finer partition τ into one for π. -/
def coarsen (h : τ ≤ π) (a : Allocation c τ) : Allocation c π :=
  ⟨fun l => Quotient.map' id (fun _ _ e => h e) (a.val l), by
    obtain ⟨g, hg⟩ := a.property
    exact ⟨g, by rw [← hg]; rfl⟩⟩

/-- Merging commutes with the parametrization by permutations. -/
@[simp] theorem coarsen_alloc (h : τ ≤ π) (g : Perm L) :
    coarsen h (alloc c τ g) = alloc c π g := rfl

/-- Merging in two steps is the same as merging at once. -/
theorem coarsen_trans (h : τ ≤ π) (k : ρ ≤ τ) (a : Allocation c ρ) :
    coarsen h (coarsen k a) = coarsen (k.trans h) a := by
  obtain ⟨_, g, rfl⟩ := a
  rfl

variable (S) (z : L × Fin 2 → R)

/-- Evaluate a polynomial in the labelled coordinates at the coordinates of the reference algebra,
relabelled by g. -/
def value (g : Perm L) : Plane S L →ₐ[S] R :=
  aeval fun v => z (g v.1, v.2)

/-- The algebra for π. A function from permutations to R belongs to it if on each allocation it is
the evaluation of a single polynomial. Different allocations may use different polynomials. -/
def sections (c : L → I) (π : Setoid I) : Subalgebra S (Perm L → R) where
  carrier := {f | ∀ a : Allocation c π, ∃ p : Plane S L,
    ∀ g, alloc c π g = a → f g = value S z g p}
  algebraMap_mem' r := fun _ => ⟨C r, fun g _ => ((value S z g).commutes r).symm⟩
  add_mem' := by
    intro f g hf hg a
    obtain ⟨p, hp⟩ := hf a
    obtain ⟨q, hq⟩ := hg a
    exact ⟨p + q, fun d hd => (congrArg₂ (· + ·) (hp d hd) (hq d hd)).trans
      (map_add _ _ _).symm⟩
  mul_mem' := by
    intro f g hf hg a
    obtain ⟨p, hp⟩ := hf a
    obtain ⟨q, hq⟩ := hg a
    exact ⟨p * q, fun d hd => (congrArg₂ (· * ·) (hp d hd) (hq d hd)).trans
      (map_mul _ _ _).symm⟩

/-- The same labelled polynomial defines a section on every allocation. -/
def polynomial (c : L → I) (π : Setoid I) : Plane S L →ₐ[S] sections S z c π :=
  (AlgHom.pi (value S z)).codRestrict _ fun p _ => ⟨p, fun _ _ => rfl⟩

variable {S z}

/-- A function in the algebra of a partition is also in the algebra of every refinement, with the
same polynomials. -/
theorem sections_mono (h : τ ≤ π) : sections S z c π ≤ sections S z c τ := by
  intro f hf a
  obtain ⟨p, hp⟩ := hf (coarsen h a)
  exact ⟨p, fun g hg => hp g (congrArg (coarsen h) hg)⟩

variable (S c z)

/-- The refinement map of §3, as the inclusion of one subalgebra in the other. -/
def restrict (h : τ ≤ π) : sections S z c π →ₐ[S] sections S z c τ :=
  Subalgebra.inclusion (sections_mono h)

/-- Restriction fixes all labelled polynomials, in particular both coordinates. -/
@[simp] theorem restrict_polynomial (h : τ ≤ π) (p : Plane S L) :
    restrict S c z h (polynomial S z c π p) = polynomial S z c τ p := rfl

/-- The identity refinement acts by the identity. -/
theorem restrict_id (π : Setoid I) :
    restrict S c z (le_refl π) = AlgHom.id S _ := rfl

/-- The refinement maps compose strictly. -/
theorem restrict_comp (h : τ ≤ π) (k : ρ ≤ τ) :
    (restrict S c z k).comp (restrict S c z h) = restrict S c z (k.trans h) := rfl

/-- Every refinement map is injective. -/
theorem restrict_injective (h : τ ≤ π) : Function.Injective (restrict S c z h) :=
  fun _ _ e => Subtype.ext (congrArg (fun v : sections S z c τ => v.val) e)

variable {S z c}

/-- Relabelling by σ sends each variable indexed by l to the one
indexed by σ(l), in both plane directions. -/
def relabel (σ : Perm L) (π : Setoid I) :
    sections S z c π →ₐ[S] sections S z c π where
  toFun f := ⟨fun g => f.val (g * σ), by
    rintro ⟨_, d, rfl⟩
    obtain ⟨p, hp⟩ := f.property (alloc c π (d * σ))
    refine ⟨rename (fun v : L × Fin 2 => (σ v.1, v.2)) p, fun g hg => ?_⟩
    have e : alloc c π (g * σ) = alloc c π (d * σ) :=
      alloc_eq_iff.mpr fun l => alloc_eq_iff.mp hg (σ l)
    dsimp only
    rw [hp _ e, value, value, aeval_rename]
    rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Relabelling is a left group action on the algebra. -/
theorem relabel_mul (σ δ : Perm L) (π : Setoid I) :
    relabel (S := S) (z := z) (c := c) (σ * δ) π =
      (relabel σ π).comp (relabel δ π) := by
  apply AlgHom.ext
  intro f
  exact Subtype.ext (funext fun g => congrArg f.val (mul_assoc g σ δ).symm)

/-- The action of the symmetric group on (3), by algebra automorphisms. -/
def symmetricAction (S : Type*) [CommRing S] [Algebra S R] (z : L × Fin 2 → R)
    (c : L → I) (π : Setoid I) : Perm L →* (sections S z c π ≃ₐ[S] sections S z c π) where
  toFun σ := AlgEquiv.ofAlgHom (relabel σ π) (relabel σ⁻¹ π)
    (by
      rw [← relabel_mul, mul_inv_cancel]
      exact AlgHom.ext fun f => Subtype.ext (funext fun g => congrArg f.val (mul_one g)))
    (by
      rw [← relabel_mul, inv_mul_cancel]
      exact AlgHom.ext fun f => Subtype.ext (funext fun g => congrArg f.val (mul_one g)))
  map_one' := AlgEquiv.ext fun f => Subtype.ext (funext fun g => congrArg f.val (mul_one g))
  map_mul' σ δ := AlgEquiv.ext fun f => DFunLike.congr_fun (relabel_mul σ δ π) f

/-- The permutation action exchanges the allocations and permutes the
labelled variables of their polynomial representatives. -/
theorem symmetricAction_polynomial (σ : Perm L) (p : Plane S L) :
    symmetricAction S z c π σ (polynomial S z c π p) =
      polynomial S z c π (rename (fun v : L × Fin 2 => (σ v.1, v.2)) p) := by
  apply Subtype.ext
  funext g
  change value S z (g * σ) p = value S z g _
  rw [value, value, aeval_rename]
  rfl

/-- Every refinement commutes with the full symmetric group. -/
theorem restrict_equivariant (h : τ ≤ π) (σ : Perm L) (f : sections S z c π) :
    restrict S c z h (symmetricAction S z c π σ f) =
      symmetricAction S z c τ σ (restrict S c z h f) := rfl

/-- A function has representatives in a set P of polynomials if on each allocation it is the
evaluation of an element of P. For the polynomials that are homogeneous of one bidegree this
describes a graded piece. -/
def HasRepresentatives (P : Set (Plane S L)) (f : sections S z c π) : Prop :=
  ∀ a : Allocation c π, ∃ p ∈ P, ∀ g, alloc c π g = a → f.val g = value S z g p

/-- A refinement map preserves the functions with representatives in P. -/
theorem restrict_hasRepresentatives (h : τ ≤ π) (P : Set (Plane S L))
    {f : sections S z c π} (hf : HasRepresentatives P f) :
    HasRepresentatives P (restrict S c z h f) := by
  intro a
  obtain ⟨p, hp, e⟩ := hf (coarsen h a)
  exact ⟨p, hp, fun g hg => e g (congrArg (coarsen h) hg)⟩

/-- A family of ideals, one for each allocation, that present the tensor products in (3). -/
abbrev Ideals (S : Type*) [CommRing S] (c : L → I) (π : Setoid I) :=
  Allocation c π → Ideal (Plane S L)

/-- The algebra (3) in this presentation, the product over the allocations of the quotients by their
ideals. -/
abbrev Product (J : Ideals S c π) := ∀ a, Plane S L ⧸ J a

/-- The ideal of each allocation consists of exactly the polynomials that vanish at all labellings
compatible with it. -/
def Presents (z : L × Fin 2 → R) (J : Ideals S c π) : Prop :=
  ∀ a p, p ∈ J a ↔ ∀ g, alloc c π g = a → value S z g p = 0

/-- The ideals of all relations, the intersections of the kernels of the evaluations at the
compatible labellings. -/
def relations (S : Type*) [CommRing S] [Algebra S R] (z : L × Fin 2 → R)
    (c : L → I) (π : Setoid I) : Ideals S c π :=
  fun a => ⨅ g : {g : Perm L // alloc c π g = a}, RingHom.ker (value S z g.val).toRingHom

/-- The ideals of all relations satisfy `Presents`, with no hypothesis. -/
theorem presents_relations : Presents z (relations S z c π) := by
  intro a p
  rw [relations, Submodule.mem_iInf]
  exact ⟨fun h g e => h ⟨g, e⟩, fun h g => h g.val g.property⟩

/-- The condition `Presents` after localization at M. A polynomial is zero in the localized quotient
of an allocation exactly when all its evaluations at compatible labellings are zero after
localization. -/
def PresentsOn (M : Submonoid S) (z : L × Fin 2 → R) (J : Ideals S c π) : Prop :=
  ∀ a p, LocalizedModule.mk (Ideal.Quotient.mk (J a) p) (1 : M) = 0 ↔
    ∀ g, alloc c π g = a → LocalizedModule.mk (value S z g p) (1 : M) = 0

/-- In a torsion-free module over a domain, an element is zero if it is zero after localization at
nonzero scalars. -/
theorem localized_zero_iff {A : Type*} [AddCommGroup A] [Module S A]
    [IsDomain S] [Module.IsTorsionFree S A] {M : Submonoid S} (hm : (0 : S) ∉ M) (x : A) :
    LocalizedModule.mk x (1 : M) = 0 ↔ x = 0 := by
  rw [← LocalizedModule.zero_mk (1 : M), LocalizedModule.mk_eq]
  simp only [one_smul, smul_zero, Submonoid.smul_def, smul_eq_zero]
  exact ⟨fun ⟨r, e⟩ => e.resolve_left (fun h => hm (h ▸ r.property)),
    fun e => ⟨1, Or.inr e⟩⟩

variable {J : Ideals S c π} {K : Ideals S c τ}

/-- For torsion-free algebras over a domain, the condition after localization implies `Presents`. In
particular this applies to flat algebras over the polynomial ring of the shifts. -/
theorem PresentsOn.descend [IsDomain S] [Module.IsTorsionFree S R]
    [∀ a, Module.IsTorsionFree S (Plane S L ⧸ J a)]
    {M : Submonoid S} (h : PresentsOn M z J) (hm : (0 : S) ∉ M) : Presents z J := by
  intro a p
  simpa only [localized_zero_iff hm, Ideal.Quotient.eq_zero_iff_mem] using h a p

/-- The evaluation at a labelling factors through the quotient of its allocation. -/
def Presents.evaluate (h : Presents z J) (g : Perm L) :
    (Plane S L ⧸ J (alloc c π g)) →ₐ[S] R :=
  Ideal.Quotient.liftₐ _ (value S z g) fun p hp => (h _ p).mp hp g rfl

/-- Send an element of the product (3) to the function of its evaluations at all labellings. -/
def Presents.realize (h : Presents z J) : Product J →ₐ[S] sections S z c π :=
  (AlgHom.pi fun g => (h.evaluate g).comp (Pi.evalAlgHom S _ (alloc c π g))).codRestrict _
    (by
      intro f a
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f a)
      refine ⟨p, fun g hg => ?_⟩
      subst a
      change h.evaluate g (f _) = _
      rw [← hp]
      rfl)

/-- The function of an element of (3) is computed from any polynomial representing its component. -/
theorem Presents.realize_apply (h : Presents z J) (f : Product J)
    {a : Allocation c π} {p : Plane S L} (hp : Ideal.Quotient.mk (J a) p = f a)
    {g : Perm L} (hg : alloc c π g = a) :
    (h.realize f).val g = value S z g p := by
  subst a
  change h.evaluate g (f _) = _
  rw [← hp]
  rfl

/-- The map from (3) to the algebra of functions is bijective. It is injective because the ideals
contain all relations, and surjective because each allocation has its own polynomial. -/
theorem Presents.bijective (h : Presents z J) : Function.Bijective h.realize := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro f hf
    funext a
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f a)
    rw [Pi.zero_apply, ← hp, Ideal.Quotient.eq_zero_iff_mem, h a p]
    intro g hg
    rw [← h.realize_apply f hp hg, hf]
    rfl
  · intro f
    choose p hp using f.property
    refine ⟨fun a => Ideal.Quotient.mk (J a) (p a), Subtype.ext (funext fun g => ?_)⟩
    exact (hp _ g rfl).symm

/-- The product (3) is isomorphic to the algebra of functions `sections`. -/
def Presents.equiv (h : Presents z J) : Product J ≃ₐ[S] sections S z c π :=
  AlgEquiv.ofBijective h.realize h.bijective

/-- The ideal of an allocation is contained in the ideal of every finer allocation that merges to
it. This is an inclusion of ideals, without taking radicals. -/
theorem Presents.le (hJ : Presents z J) (hK : Presents z K) (h : τ ≤ π)
    (a : Allocation c τ) : J (coarsen h a) ≤ K a := by
  intro p hp
  exact (hK a p).mpr fun g hg => (hJ _ p).mp hp g (congrArg (coarsen h) hg)

/-- The refinement map of (3) between the products of quotients. On each finer allocation it is
induced by the identity of the polynomial ring. -/
def refinement (hJ : Presents z J) (hK : Presents z K) (h : τ ≤ π) :
    Product J →ₐ[S] Product K :=
  AlgHom.pi fun a => (Ideal.Quotient.liftₐ (J (coarsen h a)) (Ideal.Quotient.mkₐ S (K a))
    fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr (hJ.le hK h a hp)).comp
      (Pi.evalAlgHom S _ (coarsen h a))

/-- Under the isomorphisms with the algebras of functions, the refinement map is the inclusion. -/
theorem refinement_realize (hJ : Presents z J) (hK : Presents z K) (h : τ ≤ π)
    (f : Product J) :
    hK.realize (refinement hJ hK h f) = restrict S c z h (hJ.realize f) := by
  apply Subtype.ext
  funext g
  let a := alloc c τ g
  let t := Ideal.Quotient.liftₐ (J (coarsen h a)) (Ideal.Quotient.mkₐ S (K a))
    fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr (hJ.le hK h a hp)
  change hK.evaluate g (t (f (alloc c π g))) = hJ.evaluate g (f (alloc c π g))
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f (alloc c π g))
  rw [← hp]
  rfl

/-- The refinement maps between the products of quotients compose strictly. -/
theorem refinement_comp {U : Ideals S c ρ} (hJ : Presents z J) (hK : Presents z K)
    (hU : Presents z U) (h : τ ≤ π) (k : ρ ≤ τ) :
    (refinement hK hU k).comp (refinement hJ hK h) = refinement hJ hU (k.trans h) := by
  apply AlgHom.ext
  intro f
  apply hU.bijective.1
  rw [AlgHom.comp_apply, refinement_realize, refinement_realize, refinement_realize]
  rfl

/-- The refinement map from a partition to itself is the identity. -/
theorem refinement_id (hJ : Presents z J) :
    refinement hJ hJ le_rfl = AlgHom.id S _ := by
  apply AlgHom.ext
  intro f
  apply hJ.bijective.1
  rw [refinement_realize]
  rfl

/-- The refinement map is computed from any polynomial representing the component of the merged
allocation. -/
theorem refinement_apply (hJ : Presents z J) (hK : Presents z K) (h : τ ≤ π)
    (f : Product J) (a : Allocation c τ) (p : Plane S L)
    (hp : Ideal.Quotient.mk (J (coarsen h a)) p = f (coarsen h a)) :
    refinement hJ hK h f a = Ideal.Quotient.mk (K a) p := by
  let t := Ideal.Quotient.liftₐ (J (coarsen h a)) (Ideal.Quotient.mkₐ S (K a))
    fun _ hq => Ideal.Quotient.eq_zero_iff_mem.mpr (hJ.le hK h a hq)
  change t (f (coarsen h a)) = _
  rw [← hp]
  rfl

/-- The action of the symmetric group on (3) by permuting the labels. -/
def Presents.action (hJ : Presents z J) : Perm L →* (Product J ≃ₐ[S] Product J) where
  toFun σ := (hJ.equiv.trans (symmetricAction S z c π σ)).trans hJ.equiv.symm
  map_one' := by
    apply AlgEquiv.ext
    intro f
    change hJ.equiv.symm (symmetricAction S z c π 1 (hJ.equiv f)) = f
    rw [map_one]
    exact hJ.equiv.symm_apply_apply f
  map_mul' σ δ := by
    apply AlgEquiv.ext
    intro f
    change hJ.equiv.symm (symmetricAction S z c π (σ * δ) (hJ.equiv f)) =
      hJ.equiv.symm (symmetricAction S z c π σ (hJ.equiv (hJ.equiv.symm
        (symmetricAction S z c π δ (hJ.equiv f)))))
    rw [map_mul, AlgEquiv.apply_symm_apply]
    rfl

/-- Realization intertwines the action on products and the action on sections. -/
theorem Presents.realize_action (hJ : Presents z J) (σ : Perm L) (f : Product J) :
    hJ.realize (hJ.action σ f) = symmetricAction S z c π σ (hJ.realize f) :=
  hJ.equiv.apply_symm_apply _

/-- The refinement between quotient algebras commutes with each permutation. -/
theorem refinement_equivariant (hJ : Presents z J) (hK : Presents z K) (h : τ ≤ π)
    (σ : Perm L) (f : Product J) :
    refinement hJ hK h (hJ.action σ f) = hK.action σ (refinement hJ hK h f) := by
  apply hK.bijective.1
  rw [refinement_realize, hJ.realize_action, hK.realize_action, refinement_realize]
  rfl

end
end Dolega.Refinement
