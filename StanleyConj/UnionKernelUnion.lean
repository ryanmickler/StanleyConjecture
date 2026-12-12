import StanleyConj.UnionDisjointEquations
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import Mathlib.Algebra.Homology.SingleHomology

/-!
# The affine restriction kernel on regular free chart opens

For two nonempty inputs, ordered containment implies the union equations
scheme-theoretically wherever the inputs are disjoint. The height bound of
the collision locus excludes associated points there. This identifies the
annihilator of zeroth homology with the defining union ideal, and normalized
trace identifies the homology itself with the union coordinate ring.
-/

open MvPolynomial CategoryTheory HomologicalComplex
namespace UnionCorr.Isospectral
noncomputable section
set_option maxSynthPendingDepth 6
section Augmentation
variable {S : Type} [CommRing S]

/-- Given an identification of zeroth homology with a module, the
projection from degree zero defines an augmentation to that module. -/
private def homologyAugmentation (K : ChainComplex (ModuleCat S) ℕ) {Q : ModuleCat S} (e : K.homology 0 ≅ Q) :
    K ⟶ (ChainComplex.single₀ (ModuleCat S)).obj Q :=
  (ChainComplex.toSingle₀Equiv K Q).symm ⟨K.pOpcycles 0 ≫ K.isoHomologyι₀.inv ≫ e.hom, by simp⟩

/-- An augmentation induced by an isomorphism on zeroth homology is a
quasi-isomorphism when the complex is exact in every positive degree. -/
private theorem quasiIso_homologyAugmentation (K : ChainComplex (ModuleCat S) ℕ) {Q : ModuleCat S} (e : K.homology 0 ≅ Q)
    (h : ∀ i, 0 < i → K.ExactAt i) : QuasiIso (homologyAugmentation K e) := by
  let T := (ChainComplex.single₀ (ModuleCat S)).obj Q
  let f := homologyAugmentation K e
  constructor
  intro n
  cases n with
  | succ n => exact (quasiIsoAt_iff_exactAt' f _ (ChainComplex.exactAt_succ_single_obj Q n)).mpr (h _ (by omega))
  | zero =>
    let u := T.pOpcyclesIso 1 0 (by simp) (by rfl)
    let v : K.opcycles 0 ≅ T.opcycles 0 := K.isoHomologyι₀.symm ≪≫ e ≪≫ u
    have eq : opcyclesMap f 0 = v.hom := by
      apply (cancel_epi (K.pOpcycles 0)).mp
      rw [p_opcyclesMap]
      change (homologyAugmentation K e).f 0 ≫ T.pOpcycles 0 = K.pOpcycles 0 ≫ v.hom
      rw [homologyAugmentation, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
      exact (Category.assoc _ _ _).trans (congrArg (fun z => K.pOpcycles 0 ≫ z) (Category.assoc _ _ _))
    have : IsIso (opcyclesMap f 0) := eq.symm ▸ v.isIso_hom
    have hi : homologyMap f 0 = K.isoHomologyι₀.hom ≫ opcyclesMap f 0 ≫ T.isoHomologyι₀.inv := by
      rw [← ChainComplex.isoHomologyι₀_inv_naturality, Iso.hom_inv_id_assoc]
    exact (quasiIsoAt_iff_isIso_homologyMap f 0).mpr (hi ▸ inferInstance)

/-- A complex of projective modules exact in positive degrees resolves
any module identified with its zeroth homology. The augmentation is the
degree-zero homology projection followed by the given identification.
This construction applies on principal opens and on local rings. -/
def projectiveResolutionOfHomologyZero (K : ChainComplex (ModuleCat S) ℕ)
    {Q : ModuleCat S} (e : K.homology 0 ≅ Q) (hp : ∀ n, Projective (K.X n))
    (hex : ∀ n, 0 < n → K.ExactAt n) : ProjectiveResolution Q where
  complex := K
  π := homologyAugmentation K e
  projective := hp
  quasiIso := quasiIso_homologyAugmentation K e hex

end Augmentation

variable {μ ν lam : YoungDiagram} {S : Type} [CommRing S] [Algebra ℂ S]
local notation "A" => TripleChartRing μ ν lam
variable [Algebra (TripleChartRing μ ν lam) S] [IsScalarTower ℂ (TripleChartRing μ ν lam) S]
local notation "chartMap" => IsScalarTower.toAlgHom ℂ (TripleChartRing μ ν lam) S
local notation "p₁" => AlgHom.comp chartMap (tripleChartFirst μ ν lam)
local notation "p₂" => AlgHom.comp chartMap (tripleChartSecond μ ν lam)
local notation "p₃" => AlgHom.comp chartMap (tripleChartOutput μ ν lam)
local notation "L" => orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν) p₃ p₁ p₂
local notation "I" => Module.annihilator S (HomologicalComplex.homology (C := ModuleCat S) L 0)
local notation "J" => Ideal.map (AlgHom.toRingHom (AlgHom.comp chartMap (tripleChartCoordinateMap μ ν lam))) (unionIdeal μ ν lam)
variable (s : TripleChartRing μ ν lam) [hS : IsLocalization.Away s S] [Algebra.FiniteType ℂ S] [IsRegularRing S]
variable [Module.Free S (MvPolynomial ((Cell μ ⊕ Cell ν) × Fin 2) S ⧸ orderedSpectrumFibreIdeal lam (Cell μ ⊕ Cell ν)
  ((IsScalarTower.toAlgHom ℂ (TripleChartRing μ ν lam) S).comp (tripleChartOutput μ ν lam)))]
variable [Module.Free S (MvPolynomial ((Cell μ ⊕ Cell ν) × Fin 2) S ⧸ orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν)
  ((IsScalarTower.toAlgHom ℂ (TripleChartRing μ ν lam) S).comp (tripleChartFirst μ ν lam))
  ((IsScalarTower.toAlgHom ℂ (TripleChartRing μ ν lam) S).comp (tripleChartSecond μ ν lam)))]
include hS

/-- On a regular principal open with free ordered algebras and two nonempty
inputs of matching total length, the zeroth homology annihilator is the
defining ideal of the reduced union correspondence. This equality of ideals
retains the scheme structure at collision points. -/
theorem orderedDualH0_annihilator_eq_union (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (i : Cell μ) (j : Cell ν) : I = J := by
  have hpos : 0 < μ.size + ν.size := by
    have := Finset.card_pos.mpr ⟨i.1,i.2⟩
    change 0 < μ.cells.card + ν.cells.card
    omega
  obtain ⟨h₁,h₂⟩ := input_nilradicals_le_ker_of_orderedProduct_free p₁ p₂
  apply orderedDualH0_annihilator_eq_union_of_local_equations (S := S) s e hpos
  intro q _ hout
  let V := Localization.AtPrime q.asIdeal
  let v := IsScalarTower.toAlgHom ℂ S V
  let D := Ideal.map (algebraMap S V) I
  let π := Ideal.Quotient.mkₐ ℂ D
  let t := π.comp v
  have hkill : I ≤ RingHom.ker t.toRingHom := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  have hcon := (orderedDualH0_annihilator_le_ker_iff_containment (ι := Cell μ) (κ := Cell ν)
    p₃ p₁ p₂ rfl rfl t).mp hkill
  have hout' : ¬ inputCollisionIdeal (tripleChartFirst μ ν lam) (tripleChartSecond μ ν lam) ≤
      q.asIdeal.comap (algebraMap A S) := fun h => hout (Ideal.map_le_iff_le_comap.mpr h)
  obtain ⟨r,hr,hn⟩ := Set.not_subset.mp hout'
  have hu : IsUnit ((t.comp chartMap) r) :=
    ((IsLocalization.AtPrime.isUnit_to_map_iff V q.asIdeal ((algebraMap A S) r)).mpr hn).map π.toRingHom
  have hm : C r ∈ (chartFamilyEquiv μ (tripleChartFirst μ ν lam)).val ⊔
      (chartFamilyEquiv ν (tripleChartSecond μ ν lam)).val := Ideal.Quotient.eq_zero_iff_mem.mp hr
  have hg := Ideal.mem_map_of_mem (MvPolynomial.map (t.comp chartMap).toRingHom) hm
  rw [map_C, Ideal.map_sup, ← chartFamilyEquiv_comp, ← chartFamilyEquiv_comp] at hg
  have hc := Ideal.isCoprime_iff_sup_eq.mpr
    (Ideal.eq_top_of_isUnit_mem _ hg (hu.map (C : V ⧸ D →+* MvPolynomial (Fin 2) (V ⧸ D))))
  have hker := unionIdeal_le_ker_of_disjoint_orderedContainment e (t.comp p₃) (t.comp p₁) (t.comp p₂) i j
    (fun a ha => show t ((p₁) a) = 0 from (congrArg t (h₁ ha)).trans (map_zero t))
    (fun a ha => show t ((p₂) a) = 0 from (congrArg t (h₂ ha)).trans (map_zero t))
    (by simpa only [AlgHom.comp_assoc] using hc) hcon
  have hcoord : t.comp ((chartMap).comp (tripleChartCoordinateMap μ ν lam)) =
      aeval (tripleFamilyCoordinates (t.comp p₃) (t.comp p₁) (t.comp p₂)) := by
    rw [← AlgHom.comp_assoc, comp_tripleChartCoordinateMap]
    rfl
  have hj : J ≤ RingHom.ker t.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change (t.comp ((chartMap).comp (tripleChartCoordinateMap μ ν lam))) a = 0
    rw [hcoord]
    exact hker ha
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change v a ∈ D
  exact Ideal.Quotient.eq_zero_iff_mem.mp (show π (v a) = 0 from hj ha)

/-- On the same regular principal free open the coefficient ideal representing
ordered containment is exactly the pulled-back union ideal. Thus both functors
cut out the same closed subscheme over all affine test rings. -/
theorem orderedContainmentIdeal_eq_union (e : Cell lam ≃ Cell μ ⊕ Cell ν) (i : Cell μ) (j : Cell ν) :
    orderedContainmentIdeal (ι := Cell μ) (κ := Cell ν) p₃ p₁ p₂ = J := by
  rw [← orderedDualH0_annihilator_eq_containmentIdeal (ι := Cell μ) (κ := Cell ν) p₃ p₁ p₂ rfl rfl]
  exact orderedDualH0_annihilator_eq_union s e i j

/-- Normalized trace identifies the coordinate ring of the union correspondence
with zeroth homology on each regular principal free open. This is the affine
structure-sheaf identification in Appendix F, Theorem F.1 for the ordered
Koszul model. -/
def unionQuotientEquivOrderedDualH0 (e : Cell lam ≃ Cell μ ⊕ Cell ν) (i : Cell μ) (j : Cell ν) :
    (S ⧸ J) ≃ₗ[S] (L).homology 0 :=
  (Ideal.quotientEquivAlgOfEq S (orderedDualH0_annihilator_eq_union s e i j).symm).toLinearEquiv.trans
    (orderedDualH0AffineQuotientEquiv (ι := Cell μ) (κ := Cell ν) p₃ p₁ p₂ rfl rfl)

/-- The class of a scalar in the union coordinate ring acts by that scalar
on normalized trace. In particular the structure-sheaf identification sends
one to the specified generator of the affine kernel. -/
theorem unionQuotientEquivOrderedDualH0_mk (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (i : Cell μ) (j : Cell ν) (a : S) :
    unionQuotientEquivOrderedDualH0 s e i j (Ideal.Quotient.mk J a) =
      a • orderedFamilyTraceClass (ι := Cell μ) (κ := Cell ν) p₃ p₁ p₂
        (Module.finrank S (MvPolynomial ((Cell μ ⊕ Cell ν) × Fin 2) S ⧸
          orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) p₁ p₂)) := by
  exact orderedDualH0AffineQuotientEquiv_mk p₃ p₁ p₂ rfl rfl a

/-- The dual invariant Koszul complex is a projective resolution of the
coordinate ring of the union correspondence on a regular principal open
with free ordered algebras. Its augmentation is the inverse trace
identification in degree zero. Its terms are finite projective and vanish
above twice the total input length. -/
def orderedDualKernelUnionResolution (e : Cell lam ≃ Cell μ ⊕ Cell ν) (i : Cell μ) (j : Cell ν) :
    ProjectiveResolution (ModuleCat.of S (S ⧸ J)) := by
  let t : (L).homology 0 ≅ ModuleCat.of S (S ⧸ J) :=
    (unionQuotientEquivOrderedDualH0 (S := S) s e i j).symm.toModuleIso
  refine projectiveResolutionOfHomologyZero L t ?_ ?_
  · intro k
    let : Module.Projective S ((L).X k) :=
      (orderedDualKoszulTerm_finite_projective (ι := Cell μ) (κ := Cell ν) p₃ p₁ p₂ k).2
    infer_instance
  · apply localizedTripleKernel_exact_of_regular (S := S) (Submonoid.powers s)
    rw [← Fintype.card_sum, ← Fintype.card_congr e]
    simp [Cell, YoungDiagram.size]

end
end UnionCorr.Isospectral
