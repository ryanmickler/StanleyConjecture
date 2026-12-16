import StanleyConj.UnionTypeOneBetti
import StacksFrontier.RingTheory.Dualizing.Gorenstein
import StacksFrontier.RingTheory.Dualizing.QuotientExtConcentration
import Mathlib.RingTheory.Localization.Algebra

/-!
# The last Betti number and the dualizing complex

When a Cohen–Macaulay quotient of a regular local ring has positive
codimension, a last Betti number of one implies the Stacks predicate
`Dualizing.IsGorensteinLocalRing`. We prove this from a finite projective
resolution of length at most the codimension. The proof works over
arbitrary residue fields and requires no condition of reducedness.

We use the local duality calculation of Axiom Math Stacks, revision
`012108f61d7f92a6ffc35ec3f263b6da5d438125`,
`StacksFrontier.RingTheory.Dualizing.QuotientExtConcentration`. The
concentration argument below applies the local lemma directly, so the
dimension condition is only at the closed point of the local ring.
-/

open CategoryTheory CategoryTheory.Limits
attribute [local instance 10000] HasDerivedCategory.standard

namespace UnionCorr.TypeOne
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- A cyclic module whose derived endomorphisms in degree zero form a
free module of rank one is free on its generator. Indeed a scalar
killing the generator kills all derived endomorphisms. -/
theorem cyclic_faithful {B : Type} [CommRing B] (M : ModuleCat B) (i : ℤ)
    (e : End ((DerivedCategory.singleFunctor (ModuleCat B) i).obj M) ≃ₗ[B] B)
    (h : ∃ a : M, ∀ b : M, ∃ r : B, r • a = b) : Nonempty (M ≃ₗ[B] B) := by
  obtain ⟨a,ha⟩ := h
  let φ := LinearMap.toSpanSingleton B M a
  have hi : Function.Injective φ := by
    apply (injective_iff_map_eq_zero φ).mpr
    intro r hr
    change r • a = 0 at hr
    have hz : r • 𝟙 M = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨s,rfl⟩ := ha x
      change r • s • a = 0
      rw [smul_comm,hr,smul_zero]
    let F := DerivedCategory.singleFunctor (ModuleCat B) i
    have hF : r • 𝟙 (F.obj M) = 0 := by
      simpa only [Functor.map_smul,CategoryTheory.Functor.map_id,Functor.map_zero] using congrArg F.map hz
    let t : End (F.obj M) := e.symm 1
    have ht : r • t = 0 := by
      simpa only [Linear.smul_comp, Category.id_comp, zero_comp] using
        congrArg (fun u : F.obj M ⟶ F.obj M => u ≫ t) hF
    have he := congrArg e ht
    simpa only [map_smul, t, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, map_zero] using he
  exact ⟨(LinearEquiv.ofBijective φ ⟨hi,ha⟩).symm⟩

/-- Generation over the source of a quotient map implies generation
over the quotient. We use the restricted module supplied by the
cohomology of derived coextension of scalars. -/
theorem quotient_generator {R : Type} [CommRing R] (I : Ideal R)
    (M : ModuleCat (R ⧸ I)) {E : Type} [AddCommGroup E] [Module R E]
    (e : ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj M) ≃ₗ[R] E)
    (h : ∃ x : E, ∀ y, ∃ r : R, r • x = y) :
    ∃ a : M, ∀ b : M, ∃ s : R ⧸ I, s • a = b := by
  obtain ⟨x,hx⟩ := h
  refine ⟨e.symm x, fun b => ?_⟩
  obtain ⟨r,hr⟩ := hx (e b)
  refine ⟨Ideal.Quotient.mk I r, ?_⟩
  exact (e.symm.map_smul r x).symm.trans ((congrArg e.symm hr).trans (e.symm_apply_apply b))

/-- The depth and dimension equalities over the quotient give the
Cohen–Macaulay hypothesis on the module over the ambient ring. -/
theorem ambient_cm {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (I : Ideal R) [IsLocalRing (R ⧸ I)]
    (h : Module.IsMaximalCohenMacaulay (R ⧸ I) (R ⧸ I)) :
    Module.IsCohenMacaulayAtMaximalIdeal R (R ⧸ I) := by
  have hs : Function.Surjective (algebraMap R (R ⧸ I)) := Ideal.Quotient.mk_surjective
  change (Module.depth R (IsLocalRing.maximalIdeal R) (R ⧸ I) : WithBot ℕ∞) = _
  rw [Module.depth_eq_depth_map_algebraMap hs, IsLocalRing.map_maximalIdeal_of_surjective _ hs,
    Module.supportDim_quotient_eq_ringKrullDim]
  exact h

/-- The local ring of an affine quotient at a prime is the quotient
of the ambient local ring by the localized ideal. -/
def quotientLocalEquiv {S : Type} [CommRing S] (I : Ideal S)
    (Q : Ideal (S ⧸ I)) [Q.IsPrime] :
    let P := Q.comap (Ideal.Quotient.mk I)
    Localization.AtPrime P ⧸ I.map (algebraMap S (Localization.AtPrime P)) ≃+*
      Localization.AtPrime Q := by
  let P := Q.comap (Ideal.Quotient.mk I)
  let f := Localization.localRingHom P Q (Ideal.Quotient.mk I) rfl
  have : Q.LiesOver P := ⟨rfl⟩
  have h : Submonoid.map (Ideal.Quotient.mk I) P.primeCompl = Q.primeCompl :=
    Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective Q P Ideal.Quotient.mk_surjective
  have he : RingHom.ker f = I.map (algebraMap S (Localization.AtPrime P)) := by
    have hh := IsLocalization.ker_map (S := Localization.AtPrime P)
      (Localization.AtPrime Q) (Ideal.Quotient.mk I) h
    rw [Ideal.mk_ker] at hh
    exact hh
  have hf : Function.Surjective f := Localization.surjective_localRingHom (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective P Q rfl
  exact (Ideal.quotEquivOfEq he.symm).trans (RingHom.quotientKerEquivOfSurjective hf)

open Dualizing

/-- For a Cohen–Macaulay quotient of a regular local ring, cyclicity
of Ext in its codimension implies that the ring in degree zero is a
dualizing complex. Apply local duality over the ambient ring, and then
use the calculation of the endomorphisms of the coextended complex. -/
theorem gorenstein_of_cyclic_ext {R : Type} [CommRing R] [IsRegularLocalRing R]
    (I : Ideal R) [IsLocalRing (R ⧸ I)] (c : ℕ)
    (hcm : Module.IsMaximalCohenMacaulay (R ⧸ I) (R ⧸ I))
    (hd : ringKrullDim (R ⧸ I) + c = ringKrullDim R)
    (hcyc : ∃ a : Abelian.Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R R) c,
      ∀ b, ∃ r : R, r • a = b) : IsGorensteinLocalRing (R ⧸ I) := by
  let f := Ideal.Quotient.mk I
  have hf : f.Finite := RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective
  let U := DerivedCategory.singleFunctor (ModuleCat R) 0
  let K := U.obj (ModuleCat.of R R)
  have hK : IsDualizingComplex K := Dualizing.IsRegularLocalRing.isGorensteinLocalRing R
  let L := (derivedHom.{0,0,0} f).obj K
  have hL : IsDualizingComplex L := isDualizingComplex_derivedHom_of_finite.{0,0} f hf K hK
  let H (i : ℤ) := (DerivedCategory.homologyFunctor (ModuleCat (R ⧸ I)) i).obj L
  let eSource : U.obj ((ModuleCat.restrictScalars f).obj
      (ModuleCat.of (R ⧸ I) (ULift.{0} (R ⧸ I)))) ≅ U.obj (ModuleCat.of R (R ⧸ I)) :=
    U.mapIso (uliftRestrictLinearEquiv (R := R) (A := R ⧸ I)).toModuleIso
  let E (i : ℤ) : (ModuleCat.restrictScalars f).obj (H i) ≃ₗ[R]
      DerivedCategory.Ext (U.obj (ModuleCat.of R (R ⧸ I))) K i :=
    (derivedHomHomologyLinearEquivExtStandard f K i).trans (Linear.homCongr R eSource (Iso.refl _))
  have hconc : ∀ i : ℤ, i ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat R) i).obj K) := by
    intro i hi
    rcases lt_or_gt_of_ne hi with h | h
    · exact DerivedCategory.isZero_of_isGE K 0 i h
    · exact DerivedCategory.isZero_of_isLE K 0 i h
  obtain ⟨d,hd'⟩ := exists_ringKrullDim_eq_natCast_of_isLocalRing (R ⧸ I)
  have hdR : ringKrullDim R = ((d + c : ℕ) : WithBot ℕ∞) := by
    rw [← hd, ← hd', Nat.cast_add]
  have hdM : Module.supportDim R (R ⧸ I) = d := by
    rw [Module.supportDim_quotient_eq_ringKrullDim, hd']
  have hzero (i : ℤ) (hi : i ≠ c) : IsZero (H i) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    have hsub : Subsingleton (DerivedCategory.Ext (U.obj (ModuleCat.of R (R ⧸ I))) K i) := by
      by_contra hn
      have he := eq_of_nontrivial_ext_of_isCohenMacaulayAtMaximalIdeal K hK 0 hconc
        (R ⧸ I) (ambient_cm I hcm) (d+c) d hdR hdM i (not_subsingleton_iff_nontrivial.mp hn)
      omega
    exact (E i).toEquiv.subsingleton
  obtain ⟨e⟩ := DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero L c hzero
  obtain ⟨u⟩ := nonempty_endLinearEquiv_derivedHom.{0,0} f hf K hK
  let v := (E c).trans (Abelian.Ext.homLinearEquiv (R := R)).symm
  obtain ⟨j⟩ := cyclic_faithful (H c) c ((Linear.homCongr (R ⧸ I) e.symm e.symm).trans u)
    (quotient_generator I (H c) v hcyc)
  have hM : Stacks.Duality.IsDualizingRingModule (R ⧸ I) (H c) :=
    ⟨hL.finiteCohomology c, c, (isDualizingComplex_iff_of_iso e).mp hL⟩
  exact (isDualizingComplex_iff_of_iso
    ((DerivedCategory.singleFunctor (ModuleCat (R ⧸ I)) 0).mapIso j.toModuleIso)).mp
    (isDualizingComplex_singleFunctor_zero_of_isDualizingRingModule _ _ hM)

/-- Let a Cohen–Macaulay quotient of a regular local ring have positive
codimension `c` and a finite projective resolution of length at most `c`.
If its Betti number in degree `c` is one, the quotient is Gorenstein
in the sense of `Dualizing.IsGorensteinLocalRing`. The additive functor
instance is used to express Tor by derived extension of scalars. -/
theorem gorenstein_of_last_betti_one {R : Type} [CommRing R] [IsRegularLocalRing R]
    [Functor.Additive (ModuleCat.extendScalars.{0,0,0} (algebraMap R (IsLocalRing.ResidueField R)))]
    (I : Ideal R) [IsLocalRing (R ⧸ I)] (c : ℕ) (hc : 0 < c)
    (hcm : Module.IsMaximalCohenMacaulay (R ⧸ I) (R ⧸ I))
    (hd : ringKrullDim (R ⧸ I) + c = ringKrullDim R)
    (P : ProjectiveResolution (ModuleCat.of R (R ⧸ I)))
    (hfin : ∀ i, Module.Finite R (P.complex.X i))
    (hb : ∀ i, c < i → IsZero (P.complex.X i))
    (ht : Module.finrank (IsLocalRing.ResidueField R)
      (((ModuleCat.extendScalars.{0,0,0} (algebraMap R (IsLocalRing.ResidueField R))).leftDerived c).obj
        (ModuleCat.of R (R ⧸ I))) = 1) : IsGorensteinLocalRing (R ⧸ I) :=
  gorenstein_of_cyclic_ext I c hcm hd (cyclic_of_last_betti_one P c hc hfin hb ht)

end
end UnionCorr.TypeOne
