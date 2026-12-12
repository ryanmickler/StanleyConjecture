import StanleyConj.UnionDisjointChart
import StanleyConj.UnionDisjointLift
import StanleyConj.UnionIsospectralDisjointChart
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Nakayama

/-!
# Lifting prescribed bases in the disjoint-union chart

A prescribed monomial basis lifts through a square-zero thickening when the
lifted quotient is finite projective over the base. The proof uses Nakayama's
lemma for surjectivity, followed by a projective splitting. The complement
projects into the square-zero ideal times the source, which forces that
complement to vanish. Compare Stacks Project, tags `00DV` and `0BC6`.
-/

open MvPolynomial
open scoped TensorProduct

namespace UnionCorr.Isospectral

noncomputable section

/-- Over a square-zero ideal, surjectivity after reduction and a kernel contained in the ideal
times the source give bijectivity for a finite projective target. -/
private theorem bijective_of_squareZero {R D V : Type*} [CommRing R] [AddCommGroup D]
    [AddCommGroup V] [Module R D] [Module R V] [Module.Finite R V] [Module.Projective R V]
    (J : Ideal R) (hJ : J ^ 2 = ⊥) (u : D →ₗ[R] V)
    (hs : Function.Surjective ((J • (⊤ : Submodule R V)).mkQ.comp u))
    (hk : LinearMap.ker u ≤ J • (⊤ : Submodule R D)) : Function.Bijective u := by
  have hjac : J ≤ (⊥ : Ideal R).jacobson := by
    apply le_trans _ Ideal.radical_le_jacobson
    intro r hr
    exact ⟨2, hJ ▸ J.pow_mem_pow hr 2⟩
  have hu := u.surjective_of_surjective_comp_mkQ J hjac hs
  obtain ⟨v, hv⟩ := u.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hu)
  let p : D →ₗ[R] D := LinearMap.id - v.comp u
  have hp : (⊤ : Submodule R D).map p ≤ LinearMap.ker u := by
    rw [Submodule.map_le_iff_le_comap]
    intro x _
    have h := LinearMap.congr_fun hv (u x)
    change u (v (u x)) = u x at h
    change u (x - v (u x)) = 0
    rw [map_sub, h, sub_self]
  have hzero : (J • (⊤ : Submodule R D)).map p ≤ ⊥ := by
    rw [Submodule.map_smul'']
    calc
      _ ≤ J • (J • (⊤ : Submodule R D)) := smul_mono_right J (hp.trans hk)
      _ = ⊥ := by rw [← mul_smul, ← pow_two, hJ, Submodule.bot_smul]
  refine ⟨LinearMap.ker_eq_bot.mp ?_, hu⟩
  apply le_antisymm _ bot_le
  intro x hx
  have he : p x = x := by
    change x - v (u x) = x
    rw [LinearMap.mem_ker.mp hx, map_zero, sub_zero]
  exact he ▸ hzero (Submodule.mem_map_of_mem (hk hx))

/-- A polynomial killed by coefficient reduction modulo an ideal has quotient class in the ideal
times the quotient module. -/
private theorem coeff_smul_of_map_eq_zero {R : Type*} [CommRing R] (J : Ideal R)
    (I : Ideal (MvPolynomial (Fin 2) R)) (p : MvPolynomial (Fin 2) R)
    (hp : MvPolynomial.map (Ideal.Quotient.mk J) p = 0) :
    Ideal.Quotient.mk I p ∈ J • (⊤ : Submodule R (MvPolynomial (Fin 2) R ⧸ I)) := by
  have hcoeff (d : Fin 2 →₀ ℕ) : coeff d p ∈ J := by
    have he := congrArg (coeff d) hp
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at he
    exact he
  rw [← support_sum_monomial_coeff p, map_sum]
  apply Submodule.sum_mem
  intro d _
  have he : monomial d (coeff d p) = C (coeff d p) * monomial d 1 := by
    rw [C_mul_monomial, mul_one]
  have hc := (Ideal.Quotient.mkₐ R I).commutes (coeff d p)
  change Ideal.Quotient.mk I (C (coeff d p)) = algebraMap R _ (coeff d p) at hc
  rw [he, map_mul, hc, ← Algebra.smul_def]
  exact Submodule.smul_mem_smul (hcoeff d)
    (show Ideal.Quotient.mk I (monomial d 1) ∈ (⊤ : Submodule R (MvPolynomial (Fin 2) R ⧸ I)) from
      Submodule.mem_top)

/-- A family of monomials which is a basis after reducing coefficients modulo a
square-zero ideal is already a basis of the lifted finite projective quotient. -/
theorem monomialBasisOf_of_squareZero {R : Type*} [CommRing R] {μ : YoungDiagram}
    (J : Ideal R) (hJ : J ^ 2 = ⊥) (I : Ideal (MvPolynomial (Fin 2) R))
    [Module.Finite R (MvPolynomial (Fin 2) R ⧸ I)] [Module.Projective R (MvPolynomial (Fin 2) R ⧸ I)]
    (h : MonomialBasisOf μ (I.map (MvPolynomial.map (Ideal.Quotient.mk J)))) :
    MonomialBasisOf μ I := by
  classical
  let q := Ideal.Quotient.mk J
  let f := MvPolynomial.map (σ := Fin 2) q
  let I' := I.map f
  have hf : Function.Surjective f := MvPolynomial.map_surjective q Ideal.Quotient.mk_surjective
  let Q := MvPolynomial (Fin 2) R ⧸ I
  let Q' := MvPolynomial (Fin 2) (R ⧸ J) ⧸ I'
  let g : Q →+* Q' := Ideal.quotientMap I' f Ideal.le_comap_map
  have hmono (i : Cell μ) : f (cellMono i.1) = cellMono i.1 := by
    simp [f, cellMono, MvPolynomial.map_X]
  have hC (r : R) : f (C r) = C (q r) := MvPolynomial.map_C q r
  have hred (p : MvPolynomial (Fin 2) R) (hp : f p ∈ I') :
      Ideal.Quotient.mk I p ∈ J • (⊤ : Submodule R Q) := by
    obtain ⟨r, hr, he⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hp
    have hm := coeff_smul_of_map_eq_zero J I (p - r) (by rw [map_sub, he, sub_self])
    rwa [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hr, sub_zero] at hm
  let u := Fintype.linearCombination R (fun i : Cell μ => Ideal.Quotient.mk I (cellMono i.1))
  have hu (a : Cell μ → R) : u a = Ideal.Quotient.mk I (∑ i, a i • cellMono i.1) :=
    (Fintype.linearCombination_apply R _ a).trans (ChartBasis.mk_sum I a).symm
  have hmapped (a : Cell μ → R) : g (u a) = ∑ i, q (a i) • Ideal.Quotient.mk I' (cellMono i.1) := by
    rw [hu, Ideal.quotientMap_mk, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, hC, hmono, map_mul]
    have h := (Ideal.Quotient.mkₐ (R ⧸ J) I').commutes (q (a i))
    change Ideal.Quotient.mk I' (C (q (a i))) = algebraMap (R ⧸ J) Q' (q (a i)) at h
    rw [h]
    exact (Algebra.smul_def (q (a i)) (Ideal.Quotient.mk I' (cellMono i.1))).symm
  have hsurj : Function.Surjective ((J • (⊤ : Submodule R Q)).mkQ.comp u) := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hp : Ideal.Quotient.mk I' (f p) ∈ Submodule.span (R ⧸ J)
        (Set.range (fun i : Cell μ => Ideal.Quotient.mk I' (cellMono i.1))) := by
      rw [h.2]
      exact Submodule.mem_top
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp
    choose a ha using (fun i : Cell μ => Ideal.Quotient.mk_surjective (b i))
    refine ⟨a, ?_⟩
    change Submodule.Quotient.mk (u a) = Submodule.Quotient.mk (Ideal.Quotient.mk I p)
    rw [Submodule.Quotient.eq, hu, ← map_sub]
    apply hred
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_sub, sub_eq_zero]
    have hb' : g (u a) = g (Ideal.Quotient.mk I p) := by
      rw [hmapped, Ideal.quotientMap_mk]
      change ∀ i, q (a i) = b i at ha
      simpa only [ha] using hb
    rwa [hu, Ideal.quotientMap_mk, Ideal.quotientMap_mk] at hb'
  have hker : LinearMap.ker u ≤ J • (⊤ : Submodule R (Cell μ → R)) := by
    intro a ha
    have he := hmapped a
    rw [LinearMap.mem_ker.mp ha, map_zero] at he
    have hc (i : Cell μ) : a i ∈ J :=
      Ideal.Quotient.eq_zero_iff_mem.mp (Fintype.linearIndependent_iff.mp h.1 _ he.symm i)
    have hsum : a = ∑ i : Cell μ, a i • Pi.single i (1 : R) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, mul_ite]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hc i) Submodule.mem_top
  have hu' := bijective_of_squareZero J hJ u hsurj hker
  refine ⟨linearIndependent_iff_injective_fintypeLinearCombination.mpr hu'.1, ?_⟩
  rw [← Fintype.range_linearCombination]
  exact LinearMap.range_eq_top.mpr hu'.2

section ChartMaps

variable {μ ν lam : YoungDiagram} (e : Cell lam ≃ Cell μ ⊕ Cell ν)

/-- The localization map from the pair chart ring to the determinant open for disjoint union. -/
private def pairLocalizationAlgHom : PairChartRing μ ν →ₐ[ℂ] DisjointUnionChart e :=
  IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e)

/-- Pullback from the first input chart to the disjoint-union determinant open. -/
private def disjointLeftHom : ChartRing μ →ₐ[ℂ] DisjointUnionChart e :=
  (pairLocalizationAlgHom e).comp Algebra.TensorProduct.includeLeft

/-- Pullback from the second input chart to the disjoint-union determinant open. -/
private def disjointRightHom : ChartRing ν →ₐ[ℂ] DisjointUnionChart e :=
  (pairLocalizationAlgHom e).comp Algebra.TensorProduct.includeRight

variable {T S : Type*} [CommRing T] [CommRing S] [Algebra ℂ T] [Algebra ℂ S]

/-- The pair of ideals classified by a map from the determinant open. -/
def disjointUnionFactors (f : DisjointUnionChart e →ₐ[ℂ] T) :
    Ideal (MvPolynomial (Fin 2) T) × Ideal (MvPolynomial (Fin 2) T) :=
  ((chartFamilyEquiv μ (f.comp (disjointLeftHom e))).1,
    (chartFamilyEquiv ν (f.comp (disjointRightHom e))).1)

/-- Extending scalars in a point of the disjoint-union chart extends each of its two factor ideals.
-/
theorem disjointUnionFactors_map (f : DisjointUnionChart e →ₐ[ℂ] T) (g : T →ₐ[ℂ] S) :
    disjointUnionFactors e (g.comp f) =
      ((disjointUnionFactors e f).1.map (MvPolynomial.map g.toRingHom),
        (disjointUnionFactors e f).2.map (MvPolynomial.map g.toRingHom)) := by
  apply Prod.ext
  · exact chartFamilyEquiv_comp g (f.comp (disjointLeftHom e))
  · exact chartFamilyEquiv_comp g (f.comp (disjointRightHom e))

/-- The two ideals specified by a point of the disjoint-union chart are comaximal over its
coefficient algebra. -/
theorem isCoprime_disjointUnionFactors (f : DisjointUnionChart e →ₐ[ℂ] T) :
    IsCoprime (disjointUnionFactors e f).1 (disjointUnionFactors e f).2 := by
  have hunit := (IsLocalization.Away.algebraMap_isUnit (S := DisjointUnionChart e) (pairChartDet e)).map
    f.toRingHom
  exact ((isUnit_map_pairChartDet_iff e (f.toRingHom.comp (pairChartLocalization e))).mp hunit).1

/-- The output family of the disjoint-union morphism is the intersection of the two factor ideals.
-/
theorem chartFamilyEquiv_comp_disjointUnionChartHom (f : DisjointUnionChart e →ₐ[ℂ] T) :
    (chartFamilyEquiv lam (f.comp (disjointUnionChartHom e))).1 =
      (disjointUnionFactors e f).1 ⊓ (disjointUnionFactors e f).2 := by
  rw [chartFamilyEquiv_comp, chartFamilyEquiv_disjointUnionChartHom]
  have h := isCoprime_disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))
  change IsCoprime (pointIdeal μ (pairChartLocalization e ∘ (pairChartLeft μ ν).1))
    (pointIdeal ν (pairChartLocalization e ∘ (pairChartRight μ ν).1)) at h
  rw [map_inf_of_isCoprime _ h]
  congr 1
  · exact (chartFamilyEquiv_comp f (disjointLeftHom e)).symm
  · exact (chartFamilyEquiv_comp f (disjointRightHom e)).symm

set_option maxSynthPendingDepth 4 in
/-- A disjoint pair and its union in the indicated monomial charts give a point
of the determinant open over the original base. -/
theorem exists_disjointUnionChart_of_eq_inf
    (p₁ : ChartRing μ →ₐ[ℂ] T) (p₂ : ChartRing ν →ₐ[ℂ] T) (p : ChartRing lam →ₐ[ℂ] T)
    (hc : IsCoprime (chartFamilyEquiv μ p₁).1 (chartFamilyEquiv ν p₂).1)
    (he : (chartFamilyEquiv lam p).1 = (chartFamilyEquiv μ p₁).1 ⊓ (chartFamilyEquiv ν p₂).1) :
    ∃ f : DisjointUnionChart e →ₐ[ℂ] T, f.comp (disjointUnionChartHom e) = p ∧
      disjointUnionFactors e f = ((chartFamilyEquiv μ p₁).1, (chartFamilyEquiv ν p₂).1) := by
  let q : PairChartRing μ ν →ₐ[ℂ] T := Algebra.TensorProduct.lift p₁ p₂ (fun _ _ => Commute.all _ _)
  have hq₁ : q.comp Algebra.TensorProduct.includeLeft = p₁ :=
    Algebra.TensorProduct.lift_comp_includeLeft _ _ _
  have hq₂ : q.comp Algebra.TensorProduct.includeRight = p₂ :=
    Algebra.TensorProduct.lift_comp_includeRight' _ _ _
  have hq : IsUnit (q (pairChartDet e)) := by
    apply (isUnit_map_pairChartDet_iff e q.toRingHom).mpr
    change IsCoprime (chartFamilyEquiv μ (q.comp Algebra.TensorProduct.includeLeft)).1
        (chartFamilyEquiv ν (q.comp Algebra.TensorProduct.includeRight)).1 ∧
      MonomialBasisOf lam ((chartFamilyEquiv μ (q.comp Algebra.TensorProduct.includeLeft)).1 ⊓
        (chartFamilyEquiv ν (q.comp Algebra.TensorProduct.includeRight)).1)
    rw [hq₁, hq₂, ← he]
    exact ⟨hc, (chartFamilyEquiv lam p).2⟩
  let f : DisjointUnionChart e →ₐ[ℂ] T :=
    IsLocalization.Away.liftAlgHom (pairChartDet e) (f := q) hq
  have hf : f.comp (pairLocalizationAlgHom e) = q := AlgHom.coe_ringHom_injective <|
    IsLocalization.Away.lift_comp (pairChartDet e) (g := q.toRingHom) hq
  have h₁ : f.comp (disjointLeftHom e) = p₁ := by
    rw [disjointLeftHom, ← AlgHom.comp_assoc, hf, hq₁]
  have h₂ : f.comp (disjointRightHom e) = p₂ := by
    rw [disjointRightHom, ← AlgHom.comp_assoc, hf, hq₂]
  have h : disjointUnionFactors e f = ((chartFamilyEquiv μ p₁).1, (chartFamilyEquiv ν p₂).1) := by
    rw [disjointUnionFactors, h₁, h₂]
  refine ⟨f, (chartFamilyEquiv lam).injective (Subtype.ext ?_), h⟩
  rw [chartFamilyEquiv_comp_disjointUnionChartHom, h, he]

/-- Over any coefficient algebra, the ordered pair of factor ideals determines the point of the
disjoint-union chart. -/
theorem disjointUnionFactors_injective : Function.Injective
    (disjointUnionFactors e : (DisjointUnionChart e →ₐ[ℂ] T) → _) := by
  intro f g h
  have hl : f.comp (disjointLeftHom e) = g.comp (disjointLeftHom e) :=
    (chartFamilyEquiv μ).injective (Subtype.ext (congrArg Prod.fst h))
  have hr : f.comp (disjointRightHom e) = g.comp (disjointRightHom e) :=
    (chartFamilyEquiv ν).injective (Subtype.ext (congrArg Prod.snd h))
  apply IsLocalization.algHom_ext (Submonoid.powers (pairChartDet e))
  apply Algebra.TensorProduct.ext
  · exact hl
  · exact hr

set_option maxSynthPendingDepth 4 in
set_option backward.isDefEq.respectTransparency false in
/-- A map from the pair chart ring extends to the determinant open when the pair determinant maps
to a unit. -/
private theorem exists_pairLocalization_lift (f : PairChartRing μ ν →ₐ[ℂ] T)
    (hu : IsUnit (f (pairChartDet e))) :
    ∃ g : DisjointUnionChart e →ₐ[ℂ] T, g.comp (pairLocalizationAlgHom e) = f := by
  let lift : DisjointUnionChart e →+* T := Localization.awayLift f.toRingHom (pairChartDet e) hu
  have he (x : PairChartRing μ ν) : lift (pairLocalizationAlgHom e x) = f x :=
    IsLocalization.Away.lift_eq (pairChartDet e) hu x
  let g : DisjointUnionChart e →ₐ[ℂ] T :=
    { lift with
      commutes' := fun c => (he (algebraMap ℂ (PairChartRing μ ν) c)).trans (f.commutes c) }
  exact ⟨g, AlgHom.ext he⟩

set_option maxHeartbeats 800000 in
/-- A comaximal pair of chart families whose union has the specified monomial basis
defines a unique point of the determinant open. -/
theorem exists_disjointUnionFactors {L M : Ideal (MvPolynomial (Fin 2) T)}
    (hL : MonomialBasisOf μ L) (hM : MonomialBasisOf ν M) (hc : IsCoprime L M)
    (hunion : MonomialBasisOf lam (L ⊓ M)) :
    ∃ f : DisjointUnionChart e →ₐ[ℂ] T, disjointUnionFactors e f = (L, M) := by
  let l : ChartRing μ →ₐ[ℂ] T := (chartFamilyEquiv μ).symm ⟨L, hL⟩
  let r : ChartRing ν →ₐ[ℂ] T := (chartFamilyEquiv ν).symm ⟨M, hM⟩
  let f : PairChartRing μ ν →ₐ[ℂ] T := Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)
  have hl : f.comp Algebra.TensorProduct.includeLeft = l :=
    Algebra.TensorProduct.lift_comp_includeLeft l r (fun _ _ => Commute.all _ _)
  have hr : f.comp Algebra.TensorProduct.includeRight = r :=
    Algebra.TensorProduct.lift_comp_includeRight l r (fun _ _ => Commute.all _ _)
  have hleft : pointIdeal μ (f ∘ (pairChartLeft μ ν).1) = L := by
    change (chartFamilyEquiv μ (f.comp Algebra.TensorProduct.includeLeft)).1 = L
    rw [hl, Equiv.apply_symm_apply]
  have hright : pointIdeal ν (f ∘ (pairChartRight μ ν).1) = M := by
    change (chartFamilyEquiv ν (f.comp Algebra.TensorProduct.includeRight)).1 = M
    rw [hr, Equiv.apply_symm_apply]
  have hu : IsUnit (f (pairChartDet e)) := (isUnit_map_pairChartDet_iff e f.toRingHom).mpr <| by
    change IsCoprime (pointIdeal μ (f ∘ (pairChartLeft μ ν).1))
      (pointIdeal ν (f ∘ (pairChartRight μ ν).1)) ∧ MonomialBasisOf lam
        (pointIdeal μ (f ∘ (pairChartLeft μ ν).1) ⊓ pointIdeal ν (f ∘ (pairChartRight μ ν).1))
    rw [hleft, hright]
    exact ⟨hc, hunion⟩
  obtain ⟨g, hg⟩ := exists_pairLocalization_lift e f hu
  refine ⟨g, Prod.ext ?_ ?_⟩
  · change (chartFamilyEquiv μ ((g.comp (pairLocalizationAlgHom e)).comp
      Algebra.TensorProduct.includeLeft)).1 = L
    rw [hg, hl, Equiv.apply_symm_apply]
  · change (chartFamilyEquiv ν ((g.comp (pairLocalizationAlgHom e)).comp
      Algebra.TensorProduct.includeRight)).1 = M
    rw [hg, hr, Equiv.apply_symm_apply]

/-- The square-zero lifting property for the disjoint-union morphism on these
monomial-basis charts. The lifted pair is unique even when one of the diagrams
is empty. -/
theorem existsUnique_disjointUnionChart_lift (J : Ideal T) (hJ : J ^ 2 = ⊥)
    (g : ChartRing lam →ₐ[ℂ] T) (f₀ : DisjointUnionChart e →ₐ[ℂ] (T ⧸ J))
    (h₀ : f₀.comp (disjointUnionChartHom e) = (Ideal.Quotient.mkₐ ℂ J).comp g) :
    ∃! f : DisjointUnionChart e →ₐ[ℂ] T,
      f.comp (disjointUnionChartHom e) = g ∧ (Ideal.Quotient.mkₐ ℂ J).comp f = f₀ := by
  let q := Ideal.Quotient.mkₐ ℂ J
  let I := (chartFamilyEquiv lam g).1
  let L₀ := (disjointUnionFactors e f₀).1
  let M₀ := (disjointUnionFactors e f₀).2
  have hI₀ : I.map (MvPolynomial.map q.toRingHom) = L₀ ⊓ M₀ := by
    rw [← chartFamilyEquiv_comp q g, ← h₀, chartFamilyEquiv_comp_disjointUnionChartHom]
  have hnil (x : T) (hx : x ∈ RingHom.ker q.toRingHom) : IsNilpotent x := by
    have hx' : x ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact ⟨2, Ideal.mem_bot.mp (hJ ▸ J.pow_mem_pow hx' 2)⟩
  obtain ⟨⟨L, M⟩, ⟨hLM, hc, hL₀, hM₀⟩, huniq⟩ := existsUnique_planeDisjointLift
    q.toRingHom Ideal.Quotient.mk_surjective hnil I (isCoprime_disjointUnionFactors e f₀) hI₀
  have hI : MonomialBasisOf lam I := (chartFamilyEquiv lam g).2
  let b := Module.Basis.mk hI.1 hI.2.ge
  let : Module.Finite T (MvPolynomial (Fin 2) T ⧸ L ⊓ M) :=
    hLM.symm ▸ Module.Finite.of_basis b
  let : Module.Free T (MvPolynomial (Fin 2) T ⧸ L ⊓ M) :=
    hLM.symm ▸ Module.Free.of_basis b
  obtain ⟨⟨hfL, hpL⟩, ⟨hfM, hpM⟩⟩ := finite_projective_of_disjoint T L M hc
  have hL' : MonomialBasisOf μ (L.map (MvPolynomial.map (Ideal.Quotient.mk J))) := by
    change MonomialBasisOf μ (L.map (MvPolynomial.map q.toRingHom))
    rw [hL₀]
    exact (chartFamilyEquiv μ (f₀.comp (disjointLeftHom e))).2
  have hM' : MonomialBasisOf ν (M.map (MvPolynomial.map (Ideal.Quotient.mk J))) := by
    change MonomialBasisOf ν (M.map (MvPolynomial.map q.toRingHom))
    rw [hM₀]
    exact (chartFamilyEquiv ν (f₀.comp (disjointRightHom e))).2
  have hL := monomialBasisOf_of_squareZero J hJ L hL'
  have hM := monomialBasisOf_of_squareZero J hJ M hM'
  obtain ⟨f, hf⟩ := exists_disjointUnionFactors e hL hM hc (hLM.symm ▸ hI)
  have hfg : f.comp (disjointUnionChartHom e) = g := by
    apply (chartFamilyEquiv lam).injective
    apply Subtype.ext
    rw [chartFamilyEquiv_comp_disjointUnionChartHom, hf]
    exact hLM
  refine ⟨f, ⟨hfg, ?_⟩, ?_⟩
  · apply disjointUnionFactors_injective e
    rw [disjointUnionFactors_map, hf]
    exact Prod.ext hL₀ hM₀
  · rintro f' ⟨hfg', hq'⟩
    apply disjointUnionFactors_injective e
    rw [hf]
    apply huniq
    refine ⟨?_, isCoprime_disjointUnionFactors e f', ?_, ?_⟩
    · rw [← chartFamilyEquiv_comp_disjointUnionChartHom, hfg']
    · exact congrArg Prod.fst ((disjointUnionFactors_map e f' q).symm.trans
        (congrArg (disjointUnionFactors e) hq'))
    · exact congrArg Prod.snd ((disjointUnionFactors_map e f' q).symm.trans
        (congrArg (disjointUnionFactors e) hq'))

end ChartMaps

section Etale

variable {μ ν lam : YoungDiagram} (e : Cell lam ≃ Cell μ ⊕ Cell ν)

set_option maxHeartbeats 800000 in
/-- The disjoint-union morphism is formally étale on the determinant chart, by the
square-zero lifting criterion of Stacks Project, Definition 10.150.1 (tag `00UQ`). -/
theorem disjointUnionChart_formallyEtale :
    letI := (disjointUnionChartHom e).toRingHom.toAlgebra
    Algebra.FormallyEtale (ChartRing lam) (DisjointUnionChart e) := by
  let A := ChartRing lam
  let D := DisjointUnionChart e
  let d := disjointUnionChartHom e
  let : Algebra A D := d.toRingHom.toAlgebra
  let : IsScalarTower ℂ A D := IsScalarTower.of_algHom d
  change Algebra.FormallyEtale A D
  apply Algebra.FormallyEtale.iff_comp_bijective.mpr
  intro B _ _ J hJ
  let : Algebra ℂ B := ((algebraMap A B).comp (algebraMap ℂ A)).toAlgebra
  let : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq' (R := ℂ) (S := A) (A := B) rfl
  let g := IsScalarTower.toAlgHom ℂ A B
  rw [Function.bijective_iff_existsUnique]
  intro f₀
  have h₀ : (f₀.restrictScalars ℂ).comp d = (Ideal.Quotient.mkₐ ℂ J).comp g :=
    AlgHom.ext fun a => f₀.commutes a
  obtain ⟨f, ⟨hf, hq⟩, huniq⟩ := existsUnique_disjointUnionChart_lift e J hJ g
    (f₀.restrictScalars ℂ) h₀
  let F : D →ₐ[A] B := { f.toRingHom with commutes' := fun a => AlgHom.congr_fun hf a }
  refine ⟨F, AlgHom.ext fun x => AlgHom.congr_fun hq x, ?_⟩
  intro F' hF'
  have hf' : F'.restrictScalars ℂ = f := by
    apply huniq
    exact ⟨AlgHom.ext fun a => F'.commutes a, AlgHom.ext fun x => AlgHom.congr_fun hF' x⟩
  exact AlgHom.ext fun x => AlgHom.congr_fun hf' x

/-- The determinant open is of finite type over the ground field. -/
theorem disjointUnionChart_finiteType : Algebra.FiniteType ℂ (DisjointUnionChart e) := by
  let D := DisjointUnionChart e
  let P := PairChartRing μ ν
  let : Algebra.FinitePresentation P D := IsLocalization.Away.finitePresentation (S := D) (pairChartDet e)
  let : Algebra.FiniteType ℂ P := Algebra.FiniteType.trans (S := ChartRing μ)
    inferInstance (Algebra.FiniteType.baseChange (R := ℂ) (A := ChartRing ν) (B := ChartRing μ))
  exact Algebra.FiniteType.trans (S := P) ‹_›
    (Algebra.FiniteType.of_finitePresentation (R := P) (A := D))

/-- Finite presentation makes the formal lifting statement an étale morphism of
affine charts. The source is finite type over `ℂ`, and the output chart ring is
Noetherian. -/
theorem disjointUnionChart_etale :
    letI := (disjointUnionChartHom e).toRingHom.toAlgebra
    Algebra.Etale (ChartRing lam) (DisjointUnionChart e) := by
  let A := ChartRing lam
  let D := DisjointUnionChart e
  let d := disjointUnionChartHom e
  let : Algebra A D := d.toRingHom.toAlgebra
  let : IsScalarTower ℂ A D := IsScalarTower.of_algHom d
  let : Algebra.FiniteType ℂ D := disjointUnionChart_finiteType e
  let : Algebra.FiniteType A D := Algebra.FiniteType.of_restrictScalars_finiteType ℂ A D
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  exact ⟨disjointUnionChart_formallyEtale e, Algebra.FinitePresentation.of_finiteType.mp ‹_›⟩

set_option maxSynthPendingDepth 4 in
/-- The ordered output spectrum chart pulls back to the reduction of the ordered
spectrum equations of the universal disjoint union. The radical is taken on the
total space, before any fixed-fibre specialization. -/
theorem pullback_orderedSpectrum_radical_disjointUnionChart (ι : Type*) [Fintype ι] :
    let f := MvPolynomial.map (σ := ι × Fin 2) (disjointUnionChartHom e).toRingHom
    let z := orderedChartCoordinates lam ι
    let P := orderedChartPoints lam ι
    (spectrumIdeal z.1 z.2 P).radical.map f =
      (spectrumIdeal (f ∘ z.1) (z.2.map f) (fun i => f ∘ P i)).radical := by
  let A := ChartRing lam
  let D := DisjointUnionChart e
  let d := disjointUnionChartHom e
  let : Algebra A D := d.toRingHom.toAlgebra
  let : IsScalarTower ℂ A D := IsScalarTower.of_algHom d
  let : Algebra.Etale A D := disjointUnionChart_etale e
  let A' := MvPolynomial (ι × Fin 2) A
  let D' := MvPolynomial (ι × Fin 2) D
  let : Algebra A' D' := MvPolynomial.algebraMvPolynomial
  let : Algebra.Etale A' D' := mvPolynomial_etale A D (ι × Fin 2)
  let : Algebra.FiniteType ℂ A' := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing ℂ A'
  let : Algebra.FiniteType ℂ D := disjointUnionChart_finiteType e
  let : Algebra.FiniteType ℂ D' := Algebra.FiniteType.trans (S := D) ‹_› inferInstance
  let : IsScalarTower ℂ A' D' := IsScalarTower.of_algebraMap_eq' <| by
    apply RingHom.ext
    intro c
    change MvPolynomial.C (algebraMap ℂ D c) =
      MvPolynomial.map d.toRingHom (MvPolynomial.C (algebraMap ℂ A c))
    rw [MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (d.commutes c).symm
  exact map_spectrumIdeal_radical_etale (K := ℂ)
    (orderedChartCoordinates lam ι).2 (orderedChartPoints lam ι)

end Etale

end

end UnionCorr.Isospectral
