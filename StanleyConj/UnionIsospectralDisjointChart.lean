import StanleyConj.UnionIsospectralCycle
import StanleyConj.UnionFKProductIdeals
import StanleyConj.UnionEtaleReduction
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Localization.Ideal

/-!
# The disjoint-block equations on a common affine chart

Haiman, *Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*,
arXiv:math/0010246v2, Lemma 3.3.1 (pp. 9–10), constructs the disjoint-block product
by splitting the universal family and taking its disjoint union. Here the union
and the two factors are given in monomial-basis charts over a common ring. On
the principal open determined by a selector for the two factors, their spectrum
equations coincide as ideals, before taking radicals.
-/

open MvPolynomial

namespace UnionCorr.Isospectral

noncomputable section

universe u

variable {R : Type u} {S : Type*} [CommRing R] [CommRing S]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A surjective change of coefficients kills the spectrum equations exactly when the specialized
tuple is an ordered spectrum. -/
private theorem spectrumIdeal_le_ker_iff {ρ : YoungDiagram} {v : ChartVar ρ → R}
    (f : R →+* S) (hf : Function.Surjective f) (hv : IsChartPoint ρ v) (P : ι → Fin 2 → R) :
    spectrumIdeal v hv P ≤ RingHom.ker f ↔
      HasOrderedSpectrum (pointIdeal ρ (f ∘ v)) (fun i => f ∘ P i) := by
  rw [RingHom.ker_eq_comap_bot, ← Ideal.map_le_iff_le_comap, ← eq_bot_iff,
    map_spectrumIdeal_of_surjective f hf hv,
    spectrumIdeal_eq_bot_iff, hasOrderedSpectrum_pointIdeal_iff]

/-- The cell monomials as a basis of the plane quotient defined by a chart point. -/
private def pointIdealBasis {ρ : YoungDiagram} {v : ChartVar ρ → R} (hv : IsChartPoint ρ v) :
    Module.Basis (Cell ρ) R (MvPolynomial (Fin 2) R ⧸ pointIdeal ρ v) :=
  Module.Basis.mk (chart_monomialBasis ρ v hv).1.1 (chart_monomialBasis ρ v hv).1.2.ge

/-- If the union and the two factors are given in charts over the same affine base,
the equations for the ordered spectrum of the union are exactly the sum of the
factor equations on the open specified by the selector `a`. The equality also
holds when the base has nilpotents. -/
theorem spectrumIdeal_disjoint_eq_sup {μ ν lam : YoungDiagram}
    {u : ChartVar μ → R} {v : ChartVar ν → R} {w : ChartVar lam → R}
    (hu : IsChartPoint μ u) (hv : IsChartPoint ν v) (hw : IsChartPoint lam w)
    (hunion : pointIdeal lam w = pointIdeal μ u ⊓ pointIdeal ν v)
    (P : ι → Fin 2 → R) (Q : κ → Fin 2 → R)
    (a : MvPolynomial (Fin 2) R) (ha : a ∈ pointIdeal μ u) (hb : 1 - a ∈ pointIdeal ν v)
    (hP : ∀ i, IsUnit (1 - eval (P i) a)) (hQ : ∀ j, IsUnit (eval (Q j) a)) :
    spectrumIdeal w hw (Sum.elim P Q) = spectrumIdeal u hu P ⊔ spectrumIdeal v hv Q := by
  have hc := isCoprime_of_mem (show IsCoprime a (1 - a) from ⟨1, 1, by simp⟩) ha hb
  have htest {T : Type u} [CommRing T] (f : R →+* T) (hf : Function.Surjective f) :
      spectrumIdeal w hw (Sum.elim P Q) ≤ RingHom.ker f ↔
        spectrumIdeal u hu P ⊔ spectrumIdeal v hv Q ≤ RingHom.ker f := by
    rcases subsingleton_or_nontrivial T with hT | hT
    · simp [RingHom.ker_eq_top_of_subsingleton f]
    rw [sup_le_iff, spectrumIdeal_le_ker_iff f hf hu, spectrumIdeal_le_ker_iff f hf hv,
      spectrumIdeal_le_ker_iff f hf hw]
    have hmap : pointIdeal lam (f ∘ w) = pointIdeal μ (f ∘ u) ⊓ pointIdeal ν (f ∘ v) := by
      rw [← map_pointIdeal f hw, hunion, map_inf_of_isCoprime _ hc,
        map_pointIdeal f hu, map_pointIdeal f hv]
    have ha' : MvPolynomial.map f a ∈ pointIdeal μ (f ∘ u) := by
      rw [← map_pointIdeal f hu]
      exact Ideal.mem_map_of_mem _ ha
    have hb' : 1 - MvPolynomial.map f a ∈ pointIdeal ν (f ∘ v) := by
      rw [← map_one (MvPolynomial.map f), ← map_sub, ← map_pointIdeal f hv]
      exact Ideal.mem_map_of_mem _ hb
    have hP' (i : ι) : IsUnit (1 - eval (f ∘ P i) (MvPolynomial.map f a)) := by
      rw [← map_eval, ← map_one f, ← map_sub]
      exact (hP i).map f
    have hQ' (j : κ) : IsUnit (eval (f ∘ Q j) (MvPolynomial.map f a)) := by
      rw [← map_eval]
      exact (hQ j).map f
    let b₁ := pointIdealBasis (hu.map f)
    let b₂ := pointIdealBasis (hv.map f)
    let := Module.Finite.of_basis b₁
    let := Module.Free.of_basis b₁
    let := Module.Finite.of_basis b₂
    let := Module.Free.of_basis b₂
    rw [hmap, show (fun i => f ∘ Sum.elim P Q i) =
      Sum.elim (fun i => f ∘ P i) (fun j => f ∘ Q j) from by
        funext i
        cases i <;> rfl]
    exact hasOrderedSpectrum_inf_iff_on_open_of_free _ ha' hb' hP' hQ'
  apply le_antisymm
  · have he := htest (Ideal.Quotient.mk (spectrumIdeal u hu P ⊔ spectrumIdeal v hv Q))
      Ideal.Quotient.mk_surjective
    rw [Ideal.mk_ker] at he
    exact he.mpr le_rfl
  · have he := htest (Ideal.Quotient.mk (spectrumIdeal w hw (Sum.elim P Q)))
      Ideal.Quotient.mk_surjective
    rw [Ideal.mk_ker] at he
    exact he.mp le_rfl

/-- On finite-type chart bases over an algebraically closed field, the radical of the
extended spectrum ideal agrees with the radical of the spectrum equations of the
extended family. Test both ideals against closed points of the target. -/
theorem radical_map_spectrumIdeal {K : Type*} [Field K] [IsAlgClosed K]
    [Algebra K R] [Algebra K S] [Algebra.FiniteType K S]
    {ρ : YoungDiagram} {v : ChartVar ρ → R} (hv : IsChartPoint ρ v) (P : ι → Fin 2 → R)
    (f : R →ₐ[K] S) :
    ((spectrumIdeal v hv P).map f.toRingHom).radical =
      (spectrumIdeal (f ∘ v) (hv.map f.toRingHom) (fun i => f ∘ P i)).radical := by
  apply radical_eq_of_le_ker_iff (K := K)
  intro g
  have hs : Function.Surjective g := fun x => ⟨algebraMap K S x, by simp⟩
  have hr : Function.Surjective (g.comp f) := fun x => ⟨algebraMap K R x, by simp⟩
  rw [Ideal.map_le_iff_le_comap]
  change spectrumIdeal v hv P ≤ RingHom.ker (g.comp f).toRingHom ↔
    spectrumIdeal (f ∘ v) (hv.map f.toRingHom) (fun i => f ∘ P i) ≤ RingHom.ker g.toRingHom
  exact (spectrumIdeal_le_ker_iff (g.comp f).toRingHom hr hv P).trans
    (spectrumIdeal_le_ker_iff g.toRingHom hs (hv.map f.toRingHom)
      (fun i => f.toRingHom ∘ P i)).symm

/-- Restriction of a reduced spectrum chart to a principal open. The radical here is
formed on the total chart before any specialization to a fibre. -/
theorem map_spectrumIdeal_radical_away {K : Type*} [Field K] [IsAlgClosed K]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S] [Algebra.FiniteType K S]
    (s : R) [IsLocalization.Away s S]
    {ρ : YoungDiagram} {v : ChartVar ρ → R} (hv : IsChartPoint ρ v) (P : ι → Fin 2 → R) :
    (spectrumIdeal v hv P).radical.map (algebraMap R S) =
      (spectrumIdeal (algebraMap R S ∘ v) (hv.map (algebraMap R S))
        (fun i => algebraMap R S ∘ P i)).radical := by
  rw [IsLocalization.map_radical (Submonoid.powers s)]
  exact radical_map_spectrumIdeal hv P (IsScalarTower.toAlgHom K R S)

/-- The reduced spectrum equations pull back along an étale map to the reduction of
the spectrum equations of the pulled-back family. -/
theorem map_spectrumIdeal_radical_etale {K : Type*} [Field K] [IsAlgClosed K]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S] [Algebra.FiniteType K S]
    [IsNoetherianRing R] [Algebra.Etale R S]
    {ρ : YoungDiagram} {v : ChartVar ρ → R} (hv : IsChartPoint ρ v) (P : ι → Fin 2 → R) :
    (spectrumIdeal v hv P).radical.map (algebraMap R S) =
      (spectrumIdeal (algebraMap R S ∘ v) (hv.map (algebraMap R S))
        (fun i => algebraMap R S ∘ P i)).radical := by
  rw [map_radical_eq_of_etale]
  exact radical_map_spectrumIdeal hv P (IsScalarTower.toAlgHom K R S)

end

end UnionCorr.Isospectral

open scoped TensorProduct

namespace UnionCorr

noncomputable section

variable {K A B : Type*} [Field K] [IsAlgClosed K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B]

/-- In a reduced finite-type algebra over an algebraically closed field, a function vanishing at
every rational point is zero. -/
theorem eq_zero_of_algHom_eval_zero [Algebra.FiniteType K B] [IsReduced B]
    (x : B) (h : ∀ f : B →ₐ[K] K, f x = 0) : x = 0 := by
  have he : (Ideal.span {x}).radical = (⊥ : Ideal B).radical := by
    apply Isospectral.radical_eq_of_le_ker_iff (K := K)
    intro f
    simp only [bot_le, iff_true, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact h f
  rw [Ideal.radical_bot_of_isReduced] at he
  have hm := Ideal.le_radical (I := Ideal.span {x}) (Ideal.mem_span_singleton_self x)
  rwa [he, Ideal.mem_bot] at hm

/-- The tensor product of reduced affine finite-type algebras over an algebraically
closed field is reduced. Compare Stacks Project, Lemmas 10.43.5 (tag 034N) and 33.6.7
(tag 035Z). Here only one factor needs finite type, so its closed points suffice to
detect the tensor coordinates of a nilpotent. -/
private theorem tensor_isReduced [IsReduced A] [IsReduced B] [Algebra.FiniteType K B] :
    IsReduced (A ⊗[K] B) := by
  refine ⟨fun x hx => ?_⟩
  let b := Module.Free.chooseBasis K A
  let c := Module.Free.chooseBasis K B
  let p i := (TensorProduct.lid K B).toLinearMap.comp
    (TensorProduct.map (b.coord i) (LinearMap.id : B →ₗ[K] B))
  have hp (i : Module.Free.ChooseBasisIndex K A) : p i x = 0 := by
    apply eq_zero_of_algHom_eval_zero (K := K)
    intro f
    let e : A ⊗[K] B →ₐ[K] A := Algebra.TensorProduct.lift (AlgHom.id K A)
      ((Algebra.ofId K A).comp f) (fun _ _ => Commute.all _ _)
    have hh : f.toLinearMap.comp (p i) = (b.coord i).comp e.toLinearMap := by
      apply TensorProduct.ext'
      intro a y
      simp only [p, e, LinearMap.comp_apply, AlgHom.toLinearMap_apply, TensorProduct.map_tmul,
        LinearMap.id_coe, id_eq, LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul,
        Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply]
      rw [mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    change (f.toLinearMap.comp (p i)) x = 0
    rw [hh, LinearMap.comp_apply, AlgHom.toLinearMap_apply, (hx.map e).eq_zero, map_zero]
  apply (b.tensorProduct c).repr.injective
  ext ⟨i, j⟩
  have he : (b.tensorProduct c).coord (i, j) = (c.coord j).comp (p i) := by
    apply TensorProduct.ext'
    intro a y
    simp only [Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply, p,
      LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul, smul_eq_mul, mul_comm]
  change ((b.tensorProduct c).coord (i, j)) x = (b.tensorProduct c).repr 0 (i, j)
  rw [he, LinearMap.comp_apply, hp, map_zero, map_zero, Finsupp.zero_apply]

/-- Over an algebraically closed field, the reduction of the product of two affine
finite-type closed subschemes is the product of the two reductions. -/
theorem productIdeal_radical [Algebra.FiniteType K B] (I : Ideal A) (J : Ideal B) :
    (productIdeal (K := K) I J).radical = productIdeal (K := K) I.radical J.radical := by
  let : IsReduced (A ⧸ I.radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical I)
  let : IsReduced (B ⧸ J.radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical J)
  let := tensor_isReduced (K := K) (A := A ⧸ I.radical) (B := B ⧸ J.radical)
  have hr : (productIdeal (K := K) I.radical J.radical).IsRadical :=
    (Ideal.isRadical_iff_quotient_reduced _).mpr <|
      isReduced_of_injective _ (productIdealQuotientEquiv (K := K) I.radical J.radical).injective
  apply le_antisymm
  · exact hr.radical_le_iff.mpr (sup_le_sup (Ideal.map_mono Ideal.le_radical)
      (Ideal.map_mono Ideal.le_radical))
  · exact sup_le ((Ideal.map_radical_le _).trans (Ideal.radical_mono le_sup_left))
      ((Ideal.map_radical_le _).trans (Ideal.radical_mono le_sup_right))

/-- On a principal open of the product, reducing the total product has the same ideal
as restricting the product of the two reduced total spaces. -/
theorem radical_map_productIdeal_away [Algebra.FiniteType K B] (I : Ideal A) (J : Ideal B)
    (s : A ⊗[K] B) {T : Type*} [CommRing T] [Algebra (A ⊗[K] B) T] [IsLocalization.Away s T] :
    ((productIdeal (K := K) I J).map (algebraMap (A ⊗[K] B) T)).radical =
      (productIdeal (K := K) I.radical J.radical).map (algebraMap (A ⊗[K] B) T) := by
  rw [← IsLocalization.map_radical (Submonoid.powers s), productIdeal_radical]

end

end UnionCorr
