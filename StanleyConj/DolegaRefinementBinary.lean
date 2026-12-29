import StanleyConj.DolegaRefinementDisjoint
import StanleyConj.UnionIsospectralFibre

/-!
# Two blocks with disjoint supports

Haiman, *Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*,
arXiv:math/0010246v2, Lemma 3.3.1, pp. 9–10, https://arxiv.org/pdf/math/0010246v2#page=9, identifies
the isospectral Hilbert scheme with a product over the open set where two positive numbers of labels
have disjoint positions. The library proves this on the universal chart, in
`map_orderedSpectrum_disjoint_eq_product_away`.

This file pulls it back to any family over a complex algebra S. If the plane ideal of the family is
the intersection of two comaximal ideals, the equations of its ordered cover hold on the product of
the two smaller ordered covers. On an open set of the labelled coordinates that contains this
product, the two ideals are equal. The equalities are of ideals, without taking radicals. This is
the case of two blocks of the comparison in §3 of `notes/macdonald_cumulants/schur_positivity.md`.
It is a step towards a Lean proof of `Dolega.Moving.DisjointComparisonAll`, and the main theorem
does not depend on it.
-/

open MvPolynomial Algebra.TensorProduct UnionCorr UnionCorr.Isospectral
open scoped TensorProduct

namespace Dolega.Refinement
noncomputable section

set_option maxSynthPendingDepth 6

variable {μ ν lam : YoungDiagram} {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {S : Type*} [CommRing S] [Algebra ℂ S]
variable (e : Cell lam ≃ Cell μ ⊕ Cell ν)

set_option maxHeartbeats 700000 in
/-- On the open set where the polynomial selecting the chosen allocation is invertible, the ideal of
the ordered cover equals the ideal of the product of the two smaller ordered covers. This is the
pullback of the library's comparison on the universal chart. -/
theorem binary_on_selector (p : DisjointUnionChart e →ₐ[ℂ] S)
    (a : MvPolynomial (Fin 2) (DisjointUnionChart e))
    (ha : a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).1)
    (hb : 1 - a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).2) :
    let R := MvPolynomial ((ι ⊕ κ) × Fin 2) S
    let q := p.comp (IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e))
    let s := (mapAlgHom p) (orderedBlockDenominator (ι := ι) (κ := κ) e a)
    let r := algebraMap R (Localization.Away s)
    (orderedSpectrumFibreIdeal lam (ι ⊕ κ) (p.comp (disjointUnionChartHom e))).map r =
      (orderedSpectrumFibreProductIdeal ι κ (q.comp includeLeft) (q.comp includeRight)).map r := by
  let D := OrderedDisjointUnionChart e ι κ
  let R := MvPolynomial ((ι ⊕ κ) × Fin 2) S
  let E := MvPolynomial ((ι ⊕ κ) × Fin 2) (PairChartRing μ ν)
  let t := IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e)
  let q := p.comp t
  let h : D →ₐ[ℂ] R := mapAlgHom p
  let s := orderedBlockDenominator (ι := ι) (κ := κ) e a
  let T := Localization.Away s
  let W := Localization.Away (h s)
  let r := IsScalarTower.toAlgHom ℂ R W
  let d := orderedDisjointUnionOutputHom e ι κ
  let m := orderedChartProductHom e ι κ
  let f := p.comp (disjointUnionChartHom e)
  let L : ChartRing μ →ₐ[ℂ] S := q.comp includeLeft
  let N : ChartRing ν →ₐ[ℂ] S := q.comp includeRight
  let j := fun v : ι × Fin 2 => ((Sum.inl v.1 : ι ⊕ κ), v.2)
  let k := fun v : κ × Fin 2 => ((Sum.inr v.1 : ι ⊕ κ), v.2)
  let left : OrderedChartRing μ ι →ₐ[ℂ] E :=
    aevalTower ((IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) E).comp includeLeft) (X ∘ j)
  let right : OrderedChartRing ν κ →ₐ[ℂ] E :=
    aevalTower ((IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) E).comp includeRight) (X ∘ k)
  have hm : m = (mapAlgHom t).comp (lift left right (fun _ _ => Commute.all _ _)) := rfl
  have hd : h.comp d = mapAlgHom f := by
    apply AlgHom.ext
    intro x
    change MvPolynomial.map p.toRingHom (MvPolynomial.map (disjointUnionChartHom e).toRingHom x) =
      MvPolynomial.map f.toRingHom x
    rw [MvPolynomial.map_map]
    rfl
  let jl := (rename (R := S) j).restrictScalars ℂ
  let kr := (rename (R := S) k).restrictScalars ℂ
  have hL : (h.comp m).comp includeLeft = jl.comp (mapAlgHom L) := by
    rw [hm, AlgHom.comp_assoc, AlgHom.comp_assoc, lift_comp_includeLeft]
    apply AlgHom.coe_ringHom_injective
    apply MvPolynomial.ringHom_ext
    · intro x
      change MvPolynomial.map p.toRingHom (MvPolynomial.map t.toRingHom (left (C x))) =
        rename j (MvPolynomial.map L.toRingHom (C x))
      rw [show left (C x) = C (includeLeft (R := ℂ) (S := ℂ) x) from aevalTower_C _ _ _,
        MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C, rename_C]
      rfl
    · intro i
      change MvPolynomial.map p.toRingHom (MvPolynomial.map t.toRingHom (left (X i))) =
        rename j (MvPolynomial.map L.toRingHom (X i))
      rw [show left (X i) = X (j i) from aevalTower_X _ _ _, MvPolynomial.map_X,
        MvPolynomial.map_X, MvPolynomial.map_X, rename_X]
  have hN : (h.comp m).comp includeRight = kr.comp (mapAlgHom N) := by
    rw [hm, AlgHom.comp_assoc, AlgHom.comp_assoc, lift_comp_includeRight']
    apply AlgHom.coe_ringHom_injective
    apply MvPolynomial.ringHom_ext
    · intro x
      change MvPolynomial.map p.toRingHom (MvPolynomial.map t.toRingHom (right (C x))) =
        rename k (MvPolynomial.map N.toRingHom (C x))
      rw [show right (C x) = C (includeRight (R := ℂ) x) from aevalTower_C _ _ _,
        MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C, rename_C]
      rfl
    · intro i
      change MvPolynomial.map p.toRingHom (MvPolynomial.map t.toRingHom (right (X i))) =
        rename k (MvPolynomial.map N.toRingHom (X i))
      rw [show right (X i) = X (k i) from aevalTower_X _ _ _, MvPolynomial.map_X,
        MvPolynomial.map_X, MvPolynomial.map_X, rename_X]
  have hu : IsUnit ((r.comp h).toRingHom s) := IsLocalization.Away.algebraMap_isUnit (S := W) (h s)
  let l : T →+* W := IsLocalization.Away.lift s hu
  have hl : l.comp (algebraMap D T) = (r.comp h).toRingHom := IsLocalization.Away.lift_comp s hu
  let I := (orderedChartSpectrumIdeal lam (ι ⊕ κ)).radical
  let J := productIdeal (K := ℂ) (orderedChartSpectrumIdeal μ ι).radical
    (orderedChartSpectrumIdeal ν κ).radical
  have he : I.map ((algebraMap D T).comp d.toRingHom) =
      J.map ((algebraMap D T).comp m.toRingHom) :=
    map_orderedSpectrum_disjoint_eq_product_away (ι := ι) (κ := κ) e a ha hb
  have hs := congrArg (Ideal.map l) he
  simp only [Ideal.map_map] at hs
  change I.map ((l.comp (algebraMap D T)).comp d.toRingHom) =
    J.map ((l.comp (algebraMap D T)).comp m.toRingHom) at hs
  rw [hl] at hs
  change I.map (r.comp (h.comp d)) = J.map (r.comp (h.comp m)) at hs
  unfold J at hs
  rw [hd, productIdeal, Ideal.map_sup,
    Ideal.map_mapₐ, Ideal.map_mapₐ, AlgHom.comp_assoc, hL, AlgHom.comp_assoc, hN] at hs
  change (orderedSpectrumFibreIdeal lam (ι ⊕ κ) f).map r =
    ((orderedSpectrumFibreIdeal μ ι L).map jl ⊔ (orderedSpectrumFibreIdeal ν κ N).map kr).map r
  simpa only [orderedSpectrumFibreIdeal, Ideal.map_sup,
    Ideal.map_mapₐ, AlgHom.comp_assoc, I] using hs

/-- The polynomial selecting the chosen allocation equals 1 on the product of the two smaller
ordered covers, over any base. -/
theorem binary_selector_one (p : DisjointUnionChart e →ₐ[ℂ] S)
    (a : MvPolynomial (Fin 2) (DisjointUnionChart e))
    (ha : a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).1)
    (hb : 1 - a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).2) :
    let q := p.comp (IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e))
    let s := (mapAlgHom p) (orderedBlockDenominator (ι := ι) (κ := κ) e a)
    Ideal.Quotient.mk (orderedSpectrumFibreProductIdeal ι κ (q.comp includeLeft)
      (q.comp includeRight)) s = 1 := by
  let q := p.comp (IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e))
  let L : ChartRing μ →ₐ[ℂ] S := q.comp includeLeft
  let N : ChartRing ν →ₐ[ℂ] S := q.comp includeRight
  let J := orderedSpectrumFibreProductIdeal ι κ L N
  let h : OrderedDisjointUnionChart e ι κ →ₐ[ℂ] MvPolynomial ((ι ⊕ κ) × Fin 2) S := mapAlgHom p
  let f := orderedDisjointCoefficients (ι := ι) (κ := κ) e
  let b := MvPolynomial.map p.toRingHom a
  have he := disjointUnionFactors_map e (AlgHom.id ℂ (DisjointUnionChart e)) p
  rw [AlgHom.comp_id] at he
  have hl : b ∈ (disjointUnionFactors e p).1 := by
    rw [he]
    exact Ideal.mem_map_of_mem _ ha
  have hr : 1 - b ∈ (disjointUnionFactors e p).2 := by
    rw [he, ← map_one (MvPolynomial.map p.toRingHom), ← map_sub]
    exact Ideal.mem_map_of_mem _ hb
  have heval (l : ι ⊕ κ) :
      h (eval (fun d => X (l, d)) (MvPolynomial.map f.toRingHom a)) = rename (Prod.mk l) b := by
    have hc : h.toRingHom.comp f.toRingHom = C.comp p.toRingHom :=
      RingHom.ext (MvPolynomial.map_C p.toRingHom)
    change h.toRingHom (eval (fun d => X (l, d)) (MvPolynomial.map f.toRingHom a)) = _
    rw [MvPolynomial.map_eval, MvPolynomial.map_map, hc, ← MvPolynomial.map_map]
    have hX : (h.toRingHom ∘ fun d : Fin 2 => X (l, d)) = fun d => X (l, d) :=
      funext fun d => MvPolynomial.map_X p.toRingHom (l, d)
    rw [hX, eval_map, rename_eq_aeval]
    rfl
  change Ideal.Quotient.mk J (h (orderedBlockDenominator e a)) = 1
  dsimp only [orderedBlockDenominator]
  simp only [map_mul, map_prod, map_sub, map_one]
  refine (congrArg₂ (· * ·) (Finset.prod_eq_one ?_) (Finset.prod_eq_one ?_)).trans (one_mul 1)
  · intro i _
    rw [heval (Sum.inl i), sub_eq_self, Ideal.Quotient.eq_zero_iff_mem]
    let j := fun v : ι × Fin 2 => ((Sum.inl v.1 : ι ⊕ κ), v.2)
    have hi := chartFamilyIdeal_le_comap_orderedSpectrumFibreIdeal L i hl
    have hm : rename j (rename (Prod.mk i) b) ∈ J :=
      Ideal.mem_sup_left (Ideal.mem_map_of_mem (rename j) hi)
    rw [rename_rename] at hm
    exact hm
  · intro i _
    rw [heval (Sum.inr i), ← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    let k := fun v : κ × Fin 2 => ((Sum.inr v.1 : ι ⊕ κ), v.2)
    have hi := chartFamilyIdeal_le_comap_orderedSpectrumFibreIdeal N i hr
    have hm : rename k (rename (Prod.mk i) (1 - b)) ∈ J :=
      Ideal.mem_sup_right (Ideal.mem_map_of_mem (rename k) hi)
    rw [rename_rename, map_sub, map_one] at hm
    have ht := J.neg_mem hm
    rw [neg_sub] at ht
    exact ht

include e in
/-- Suppose that the plane ideal of a family is the intersection of two comaximal ideals of
families. Then the equations of its ordered cover hold on the product of the two smaller ordered
covers. -/
theorem binary_containment (p : ChartRing lam →ₐ[ℂ] S)
    (p₁ : ChartRing μ →ₐ[ℂ] S) (p₂ : ChartRing ν →ₐ[ℂ] S)
    (hc : IsCoprime (chartFamilyEquiv μ p₁).1 (chartFamilyEquiv ν p₂).1)
    (he : (chartFamilyEquiv lam p).1 = (chartFamilyEquiv μ p₁).1 ⊓ (chartFamilyEquiv ν p₂).1) :
    orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂ := by
  obtain ⟨f, hf, hfac⟩ := exists_disjointUnionChart_of_eq_inf e p₁ p₂ p hc he
  obtain ⟨a, ha, hb⟩ := exists_disjointUnionChart_selector e
  let q := f.comp (IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e))
  let q₁ : ChartRing μ →ₐ[ℂ] S := q.comp includeLeft
  let q₂ : ChartRing ν →ₐ[ℂ] S := q.comp includeRight
  change ((chartFamilyEquiv μ q₁).1, (chartFamilyEquiv ν q₂).1) = _ at hfac
  have h₁ : q₁ = p₁ := (chartFamilyEquiv μ).injective (Subtype.ext (congrArg Prod.fst hfac))
  have h₂ : q₂ = p₂ := (chartFamilyEquiv ν).injective (Subtype.ext (congrArg Prod.snd hfac))
  rw [← hf, ← h₁, ← h₂]
  let s := (mapAlgHom f) (orderedBlockDenominator (ι := ι) (κ := κ) e a)
  have hs : IsUnit (Ideal.Quotient.mk (orderedSpectrumFibreProductIdeal ι κ q₁ q₂) s) :=
    (binary_selector_one (ι := ι) (κ := κ) e f a ha hb).symm ▸ isUnit_one
  exact (ideal_le_iff_map_away_of_isUnit (T := Localization.Away s) _ _ hs).mpr
    (binary_on_selector (ι := ι) (κ := κ) e f a ha hb).le

end
end Dolega.Refinement
