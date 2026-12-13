import StanleyConj.UnionDisjointEtale
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Étale base change for splitting one chart

For §3, Lemma 5 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026), a
decomposition into disjoint factors must lift along a tangent vector.
We further keep a reduced finite type base on which a specified
non-zero-divisor stays regular. This lets us test smaller union equations
on the dense disjoint graph before specializing to the dual numbers.
-/

open scoped TensorProduct
open MvPolynomial
namespace UnionCorr.StanleySmooth.Horn.Etale
open Isospectral
noncomputable section

variable {R A D : Type} [CommRing R] [CommRing A] [CommRing D]
  [Algebra ℂ R] [Algebra ℂ A] [Algebra ℂ D]

/-- Projection of the complex dual numbers to their residue field. -/
abbrev residue : DualNumber ℂ →ₐ[ℂ] ℂ := TrivSqZeroExt.fstHom ℂ ℂ ℂ

omit [Algebra ℂ A] [Algebra ℂ D] in
/-- Reduction along an étale map of Noetherian algebras preserves a zero
nilradical, by the radical base change theorem for the zero ideal. -/
theorem reduced_of_etale [Algebra A D] [IsNoetherianRing A] [IsReduced A]
    [Algebra.Etale A D] : IsReduced D := by
  have h := map_radical_eq_of_etale (S := D) (⊥ : Ideal A)
  rw [Ideal.radical_bot_of_isReduced, Ideal.map_bot] at h
  exact Ideal.isRadical_bot_iff.mp (Ideal.radical_eq_iff.mp h.symm)

/-- Form the fibre product of a reduced affine base with an étale chart.
Compatible dual number points yield a point of the fibre product.
Flatness preserves regularity of the specified function on the base. -/
theorem extend [Algebra.FiniteType ℂ A] [IsReduced A]
    (r : R →ₐ[ℂ] A) (d : R →ₐ[ℂ] D)
    (he : letI := d.toRingHom.toAlgebra; Algebra.Etale R D)
    (a : A) (ha : IsSMulRegular A a)
    (g : A →ₐ[ℂ] DualNumber ℂ) (f : D →ₐ[ℂ] DualNumber ℂ)
    (h : f.comp d = g.comp r) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : Algebra.FiniteType ℂ B)
      (_ : IsReduced B) (j : A →ₐ[ℂ] B) (k : D →ₐ[ℂ] B) (u : B →ₐ[ℂ] DualNumber ℂ),
      IsSMulRegular B (j a) ∧ k.comp d = j.comp r ∧ u.comp j = g ∧ u.comp k = f := by
  let : Algebra R D := d.toRingHom.toAlgebra
  let : IsScalarTower ℂ R D := IsScalarTower.of_algHom d
  let : Algebra R A := r.toRingHom.toAlgebra
  let : IsScalarTower ℂ R A := IsScalarTower.of_algHom r
  let : Algebra.Etale R D := he
  let B := A ⊗[R] D
  let : Algebra.Etale A B := inferInstanceAs (Algebra.Etale A (A ⊗[R] D))
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let : IsReduced B := reduced_of_etale (A := A)
  let : Algebra.FiniteType ℂ B := Algebra.FiniteType.trans (S := A)
    inferInstance (Algebra.FiniteType.of_finitePresentation (R := A) (A := B))
  let j : A →ₐ[ℂ] B := (Algebra.TensorProduct.includeLeft (R := R) (S := R) (B := D)).restrictScalars ℂ
  let k : D →ₐ[ℂ] B := (Algebra.TensorProduct.includeRight (R := R) (A := A)).restrictScalars ℂ
  let : Algebra R (DualNumber ℂ) := (g.comp r).toRingHom.toAlgebra
  let : IsScalarTower ℂ R (DualNumber ℂ) := IsScalarTower.of_algHom (g.comp r)
  let g' : A →ₐ[R] DualNumber ℂ := { g.toRingHom with commutes' := fun _ => rfl }
  let f' : D →ₐ[R] DualNumber ℂ :=
    { f.toRingHom with commutes' := fun x => DFunLike.congr_fun h x }
  let u : B →ₐ[R] DualNumber ℂ :=
    Algebra.TensorProduct.lift g' f' fun _ _ => Commute.all _ _
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, j, k,
    u.restrictScalars ℂ, IsSMulRegular.of_flat (S := B) ha, ?_, ?_, ?_⟩
  · ext x
    change Algebra.TensorProduct.includeRight (R := R) (A := A) (algebraMap R D x) =
      Algebra.TensorProduct.includeLeft (R := R) (S := R) (B := D) (algebraMap R A x)
    rw [AlgHom.commutes, AlgHom.commutes]
  · exact congrArg (AlgHom.restrictScalars ℂ)
      (show u.comp Algebra.TensorProduct.includeLeft = g' from
        Algebra.TensorProduct.lift_comp_includeLeft _ _ _)
  · exact congrArg (AlgHom.restrictScalars ℂ)
      (show u.comp Algebra.TensorProduct.includeRight = f' from
        Algebra.TensorProduct.lift_comp_includeRight' _ _ _)

variable {μ ν lam : YoungDiagram}

/-- The first factor morphism on the determinant open in the pair of charts. -/
def left (e : Cell lam ≃ Cell μ ⊕ Cell ν) :
    ChartRing μ →ₐ[ℂ] DisjointUnionChart e :=
  (IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e)).comp
    Algebra.TensorProduct.includeLeft

/-- The second factor morphism on the same open. -/
def right (e : Cell lam ≃ Cell μ ⊕ Cell ν) :
    ChartRing ν →ₐ[ℂ] DisjointUnionChart e :=
  (IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e)).comp
    Algebra.TensorProduct.includeRight

/-- The three charts of a complex point of the determinant open represent
a disjoint pair and its union. -/
theorem side_graph (e : Cell lam ≃ Cell μ ⊕ Cell ν) (p : DisjointUnionChart e →ₐ[ℂ] ℂ) :
    Sum.elim (chartHomEquiv μ (p.comp (left e))).val
      (Sum.elim (chartHomEquiv ν (p.comp (right e))).val
        (chartHomEquiv lam (p.comp (disjointUnionChartHom e))).val) ∈ unionSet μ ν lam :=
  ⟨(chartHomEquiv μ _).property, (chartHomEquiv ν _).property, (chartHomEquiv lam _).property,
    Ideal.isCoprime_iff_sup_eq.mp (isCoprime_disjointUnionFactors e p),
    chartFamilyEquiv_comp_disjointUnionChartHom e p⟩

/-- The chosen disjoint pair over the residue field lifts along an
infinitesimal motion of its union by the square-zero lifting theorem. -/
theorem lift_pair (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (p : ChartRing lam →ₐ[ℂ] DualNumber ℂ) (x : ChartVar μ → ℂ) (y : ChartVar ν → ℂ)
    (h : Sum.elim x (Sum.elim y (chartHomEquiv lam (residue.comp p)).val) ∈ unionSet μ ν lam) :
    ∃ f : DisjointUnionChart e →ₐ[ℂ] DualNumber ℂ, f.comp (disjointUnionChartHom e) = p ∧
      (chartHomEquiv μ ((residue.comp f).comp (left e))).val = x ∧
      (chartHomEquiv ν ((residue.comp f).comp (right e))).val = y := by
  let p₁ := (chartHomEquiv μ).symm ⟨x, h.1⟩
  let p₂ := (chartHomEquiv ν).symm ⟨y, h.2.1⟩
  have hx : (chartHomEquiv μ p₁).val = x := congrArg Subtype.val ((chartHomEquiv μ).apply_symm_apply _)
  have hy : (chartHomEquiv ν p₂).val = y := congrArg Subtype.val ((chartHomEquiv ν).apply_symm_apply _)
  have h₁ : (chartFamilyEquiv μ p₁).val = pointIdeal μ x := congrArg (pointIdeal μ) hx
  have h₂ : (chartFamilyEquiv ν p₂).val = pointIdeal ν y := congrArg (pointIdeal ν) hy
  obtain ⟨f₀, hf₀, hpair⟩ := exists_disjointUnionChart_of_eq_inf e p₁ p₂ (residue.comp p)
    (by rw [h₁, h₂]; exact Ideal.isCoprime_iff_sup_eq.mpr h.2.2.2.1)
    (by rw [h₁, h₂]; exact h.2.2.2.2)
  let J := TrivSqZeroExt.kerIdeal ℂ ℂ
  let q := Ideal.Quotient.mkₐ ℂ J
  let i := Algebra.ofId ℂ (DualNumber ℂ)
  have he (a b : DualNumber ℂ) : q a = q b ↔ residue a = residue b := by
    change Ideal.Quotient.mk J a = Ideal.Quotient.mk J b ↔ _
    rw [Ideal.Quotient.eq]
    change residue (a-b) = 0 ↔ _
    rw [map_sub, sub_eq_zero]
  have hi (a : ℂ) : residue (i a) = a := rfl
  have hs : ((q.comp i).comp f₀).comp (disjointUnionChartHom e) = q.comp p := by
    rw [AlgHom.comp_assoc, hf₀]
    apply AlgHom.ext
    intro a
    exact (he _ _).mpr (hi _)
  obtain ⟨f, ⟨hf, hq⟩, -⟩ := existsUnique_disjointUnionChart_lift e J
    (TrivSqZeroExt.kerIdeal_sq ℂ ℂ) p _ hs
  have hreduce : residue.comp f = f₀ :=
    AlgHom.ext fun a => ((he _ _).mp (DFunLike.congr_fun hq a)).trans (hi _)
  have hx' : f₀.comp (left e) = p₁ := (chartFamilyEquiv μ).injective
    (Subtype.ext (congrArg Prod.fst hpair))
  have hy' : f₀.comp (right e) = p₂ := (chartFamilyEquiv ν).injective
    (Subtype.ext (congrArg Prod.snd hpair))
  exact ⟨f, hf, by rw [hreduce, hx', hx], by rw [hreduce, hy', hy]⟩

/-- Size additivity provides the indexing equivalence for the determinant
which compares the monomial basis of a union with the two factor bases. -/
def cellEquiv (hs : lam.size = μ.size + ν.size) : Cell lam ≃ Cell μ ⊕ Cell ν :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    exact hs)

/-- On any reduced finite type complex base with a dual number point, a
prescribed decomposition at its residue point extends after étale base
change. The two factors are in the specified charts, every complex fibre
lies on the disjoint graph, and a regular base function stays regular. -/
theorem split_chart [Algebra.FiniteType ℂ A] [IsReduced A]
    (hs : lam.size = μ.size + ν.size) {a : A} (ha : IsSMulRegular A a)
    (g : A →ₐ[ℂ] DualNumber ℂ) (z : ChartVar lam → A)
    (hz : IsChartPoint lam z) (x : ChartVar μ → ℂ) (y : ChartVar ν → ℂ)
    (h : Sum.elim x (Sum.elim y (residue ∘ g ∘ z)) ∈ unionSet μ ν lam) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : Algebra.FiniteType ℂ B)
      (_ : IsReduced B) (j : A →ₐ[ℂ] B) (u : B →ₐ[ℂ] DualNumber ℂ)
      (l : ChartVar μ → B) (r : ChartVar ν → B),
      IsSMulRegular B (j a) ∧ u.comp j = g ∧ IsChartPoint μ l ∧ IsChartPoint ν r ∧
      residue ∘ u ∘ l = x ∧ residue ∘ u ∘ r = y ∧
      ∀ p : B →ₐ[ℂ] ℂ, Sum.elim (p ∘ l) (Sum.elim (p ∘ r) (p ∘ j ∘ z)) ∈ unionSet μ ν lam := by
  let e := cellEquiv hs
  let t := (chartHomEquiv lam).symm ⟨z, hz⟩
  have ht : (chartHomEquiv lam t).val = z :=
    congrArg Subtype.val ((chartHomEquiv lam).apply_symm_apply _)
  obtain ⟨f, hf, hx, hy⟩ := lift_pair e (g.comp t) x y (by
    change Sum.elim x (Sum.elim y (residue ∘ g ∘ (chartHomEquiv lam t).val)) ∈ _
    rw [ht]
    exact h)
  obtain ⟨B, i₁, i₂, i₃, i₄, j, k, u, hj, hk, hg, hu⟩ :=
    extend t (disjointUnionChartHom e) (disjointUnionChart_etale e) a ha g f hf
  refine ⟨B, i₁, i₂, i₃, i₄, j, u, _, _, hj, hg, (chartHomEquiv μ (k.comp (left e))).property,
    (chartHomEquiv ν (k.comp (right e))).property, ?_, ?_, ?_⟩
  · rw [← hu] at hx
    exact hx
  · rw [← hu] at hy
    exact hy
  · intro p
    have hh := side_graph e (p.comp k)
    rw [AlgHom.comp_assoc p k (disjointUnionChartHom e), hk] at hh
    rw [← ht]
    exact hh

end
end UnionCorr.StanleySmooth.Horn.Etale
