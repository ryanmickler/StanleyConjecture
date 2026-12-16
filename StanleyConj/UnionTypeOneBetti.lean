import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Last Betti number and generators of the last Ext module

For a finite projective resolution over a commutative local ring,
the last Betti number is the dimension of the kernel of the last
differential after reduction to the residue field. In positive degree,
if this dimension is one, the last Ext module is cyclic. The proof
also applies to nonminimal resolutions such as the ordered resolution.
-/

open CategoryTheory Module IsLocalRing TensorProduct
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace UnionCorr.TypeOne
variable {R M N : Type} [CommRing R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
local notation "k" => ResidueField R

/-- Reduction modulo the maximal ideal is onto for every base change
to the residue field. Its kernel is the maximal ideal times the source. -/
theorem residue_base_change [Module k N] [IsScalarTower R k N]
    {f : M →ₗ[R] N} (h : IsBaseChange k f) :
    Function.Surjective f ∧ LinearMap.ker f = maximalIdeal R • (⊤ : Submodule R M) := by
  let e := quotTensorEquivQuotSMul M (maximalIdeal R)
  have hf (x : M) : h.equiv.symm (f x) = (1 : k) ⊗ₜ[R] x := by
    apply h.equiv.symm_apply_eq.mpr
    rw [h.equiv_tmul, one_smul]
  constructor
  · intro y
    obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective _ (e (h.equiv.symm y))
    refine ⟨x, h.equiv.symm.injective (e.injective ?_)⟩
    rw [hf]
    exact (quotTensorEquivQuotSMul_mk_one_tmul _ x).trans hx
  · ext x
    rw [LinearMap.mem_ker, ← h.equiv.symm.map_eq_zero_iff, hf, ← e.map_eq_zero_iff]
    change quotTensorEquivQuotSMul M (maximalIdeal R) (1 ⊗ₜ[R] x) = 0 ↔ _
    rw [quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero]

/-- If the reduction of a map between finite free modules has a
one-dimensional kernel, its transpose has cyclic cokernel. We extend a
nonzero functional on the kernel and lift it to the dual of the source. -/
theorem exists_dual_generator [Free R M] [Module.Finite R M] [Free R N] [Module.Finite R N]
    (d : M →ₗ[R] N) (h : finrank k (d.baseChange k).ker = 1) :
    ∃ f : Dual R M, ∀ g : Dual R M, ∃ (r : R) (u : Dual R N), r • f + d.dualMap u = g := by
  have m : IsBaseChange k (TensorProduct.mk R k M 1) :=
    .of_equiv (LinearEquiv.refl _ _) (fun _ => rfl)
  have n : IsBaseChange k (TensorProduct.mk R k N 1) :=
    .of_equiv (LinearEquiv.refl _ _) (fun _ => rfl)
  let D := d.baseChange k
  have hD : finrank k (Dual k D.ker) = 1 := (@Subspace.dual_finrank_eq k ↥D.ker _ _ _).trans h
  obtain ⟨a,_,ha⟩ := finrank_eq_one_iff'.mp hD
  obtain ⟨b,hb⟩ := @LinearMap.dualMap_surjective_of_injective k ↥D.ker
    (k ⊗[R] M) _ _ _ _ _ D.ker.subtype D.ker.subtype_injective a
  obtain ⟨f,hf⟩ := (residue_base_change m.dual).1 b
  let P := Submodule.span R {f} ⊔ d.dualMap.range
  suffices hs : (⊤ : Submodule R (Dual R M)) ≤ P by
    refine ⟨f, fun g => ?_⟩
    obtain ⟨u,hu,v,⟨w,rfl⟩,he⟩ := Submodule.mem_sup.mp (hs (Submodule.mem_top (x := g)))
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact ⟨r,w,he⟩
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R) (Module.Finite.fg_top)
    (by rw [jacobson_eq_maximalIdeal _ bot_ne_top])
  intro g _
  obtain ⟨s,hs⟩ := ha (D.ker.subtype.dualMap (m.toDual g))
  obtain ⟨r,rfl⟩ := IsLocalRing.residue_surjective s
  have hd : m.toDual (g - r • f) ∈ D.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    rw [map_sub, map_smul, hf, LinearMap.sub_apply, sub_eq_zero]
    rw [← hb] at hs
    exact (LinearMap.congr_fun hs ⟨x,hx⟩).symm
  obtain ⟨c,hc⟩ := hd
  obtain ⟨u,rfl⟩ := (residue_base_change n.dual).1 c
  refine Submodule.mem_sup.mpr ⟨r • f + d.dualMap u, Submodule.mem_sup.mpr
    ⟨_,Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)),_,⟨u,rfl⟩,rfl⟩,
    g - r • f - d.dualMap u, ?_, by abel⟩
  rw [← (residue_base_change m.dual).2, LinearMap.mem_ker, map_sub, ← hc, sub_eq_zero]
  apply m.algHom_ext
  intro x
  rw [m.toDual_comp_apply]
  change n.toDual u ((d.baseChange k) ((1 : k) ⊗ₜ[R] x)) = _
  exact n.toDual_comp_apply u (d x)

/-- For a projective resolution by finite modules over a local ring,
assume the term in degree `p + 2` vanishes. If the differential from
degree `p + 1` has nullity one modulo the maximal ideal, then Ext in
degree `p + 1` with coefficients in the ring is cyclic. -/
theorem top_ext_cyclic {X : ModuleCat R} (P : ProjectiveResolution X)
    (p : ℕ) (hfin : ∀ i, Module.Finite R (P.complex.X i))
    (hb : Limits.IsZero (P.complex.X (p+2)))
    (ht : finrank k ((P.complex.d (p+1) p).hom.baseChange k).ker = 1) :
    ∃ a : Abelian.Ext X (ModuleCat.of R R) (p+1), ∀ b, ∃ r : R, r • a = b := by
  have hfree (i : ℕ) : Free R (P.complex.X i) := by
    let := hfin i
    let := P.projective i
    let := ModuleCat.projective_of_module_projective (P.complex.X i)
    exact Module.free_of_flat_of_isLocalRing
  let := hfin p
  let := hfin (p+1)
  let := hfree p
  let := hfree (p+1)
  obtain ⟨f,hf⟩ := exists_dual_generator (P.complex.d (p+1) p).hom ht
  let F : P.complex.X (p+1) ⟶ ModuleCat.of R R := ModuleCat.ofHom f
  refine ⟨P.extMk F (p+2) rfl (hb.eq_of_src _ _), fun b => ?_⟩
  obtain ⟨g,hg,rfl⟩ := P.extMk_surjective b (p+2) rfl
  obtain ⟨r,u,hu⟩ := hf g.hom
  refine ⟨r, ?_⟩
  rw [Abelian.Ext.smul_eq_comp_mk₀, P.extMk_comp_mk₀, eq_comm, ← sub_eq_zero, P.sub_extMk,
    P.extMk_eq_zero_iff _ _ _ _ p rfl]
  refine ⟨ModuleCat.ofHom u, ?_⟩
  rw [Linear.comp_smul, Category.comp_id]
  exact ModuleCat.hom_ext (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hu))

/-- If the term in degree `p + 2` of a projective resolution vanishes,
the Betti number in degree `p + 1` equals the dimension of the kernel
of the differential in that degree after reduction to the residue field. -/
theorem last_betti_eq_kernel {X : ModuleCat R} (P : ProjectiveResolution X)
    [Functor.Additive (ModuleCat.extendScalars.{0,0,0} (algebraMap R k))]
    (p : ℕ) (hb : Limits.IsZero (P.complex.X (p+2))) :
    finrank k (((ModuleCat.extendScalars.{0,0,0} (algebraMap R k)).leftDerived (p+1)).obj X) =
      finrank k ((P.complex.d (p+1) p).hom.baseChange k).ker := by
  let F := ModuleCat.extendScalars.{0,0,0} (algebraMap R k)
  let L := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  have hz : Limits.IsZero (L.X (p+2)) := F.map_isZero hb
  let u := L.isoHomologyπ (p+2) (p+1) (by simp) (hz.eq_of_src _ _)
  let v := (L.cyclesIsKernel (p+1) p (by simp)).conePointUniqueUpToIso
    (ModuleCat.kernelIsLimit (L.d (p+1) p))
  let e := P.isoLeftDerivedObj F (p+1) ≪≫ u.symm ≪≫ v
  exact e.toLinearEquiv.finrank_eq

/-- Given a finite projective resolution of length at most `c > 0`,
if Tor in degree `c` with the residue field has dimension one, then
Ext in degree `c` with coefficients in the ring is cyclic. -/
theorem cyclic_of_last_betti_one {X : ModuleCat R} (P : ProjectiveResolution X)
    [Functor.Additive (ModuleCat.extendScalars.{0,0,0} (algebraMap R k))]
    (c : ℕ) (hc : 0 < c) (hfin : ∀ i, Module.Finite R (P.complex.X i))
    (hb : ∀ i, c < i → Limits.IsZero (P.complex.X i))
    (ht : finrank k (((ModuleCat.extendScalars.{0,0,0} (algebraMap R k)).leftDerived c).obj X) = 1) :
    ∃ a : Abelian.Ext X (ModuleCat.of R R) c, ∀ b, ∃ r : R, r • a = b := by
  cases c with
  | zero => omega
  | succ p =>
    rw [last_betti_eq_kernel P p (hb _ (by omega))] at ht
    exact top_ext_cyclic P p hfin (hb _ (by omega)) ht

end UnionCorr.TypeOne
end
