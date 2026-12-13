import StanleyConj.UnionChartCover
import StanleyConj.UnionOrderedDisjointChart
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Finite ordered families and their isospectral fibres

Haiman, *Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*,
[arXiv:math/0010246v2](https://arxiv.org/abs/math/0010246v2), §3.7, embeds the
isospectral scheme into the product of copies of the tautological family. On an
affine chart this means that the equations of the Hilbert point hold in every
block of plane coordinates of the ordered family. These equations imply finiteness
over any affine base. At a complex point, enumerating the support cycle supplies
a point of the fibre when the number of labels equals the colength.
-/

open MvPolynomial
open scoped TensorProduct

namespace UnionCorr.Isospectral

noncomputable section

variable {μ : YoungDiagram} {ι : Type*} [Fintype ι]

section Family

variable {R : Type*} [CommRing R] [Algebra ℂ R]

set_option maxSynthPendingDepth 4 in
/-- Each labelled projection of an isospectral chart family factors through the
tautological plane family, scheme-theoretically over its entire affine base. -/
theorem chartFamilyIdeal_le_comap_orderedSpectrumFibreIdeal
    (p : ChartRing μ →ₐ[ℂ] R) (i : ι) :
    (chartFamilyEquiv μ p).1 ≤
      (orderedSpectrumFibreIdeal μ ι p).comap (rename (Prod.mk i)) := by
  rw [chartFamilyEquiv_eq_map, Ideal.map_le_iff_le_comap]
  intro b hb
  let A := OrderedChartRing μ ι
  let z := orderedChartCoordinates μ ι
  let P := orderedChartPoints μ ι
  let f : A →ₐ[ℂ] MvPolynomial (ι × Fin 2) R := mapAlgHom p
  have hchart : MvPolynomial.map (C (σ := ι × Fin 2)) b ∈ pointIdeal μ z.1 := by
    change _ ∈ (chartFamilyEquiv μ (IsScalarTower.toAlgHom ℂ (ChartRing μ) A)).1
    rw [chartFamilyEquiv_eq_map]
    exact Ideal.mem_map_of_mem _ hb
  have hs := eval_mem_spectrumIdeal_radical_of_mem_pointIdeal z.2 P hchart i
  have hm := Ideal.mem_map_of_mem f hs
  have he : f (eval (P i) (MvPolynomial.map C b)) = rename (Prod.mk i) (MvPolynomial.map p.toRingHom b) := by
    change f.toRingHom (eval (P i) (MvPolynomial.map C b)) = _
    rw [map_eval, MvPolynomial.map_map]
    have hc : f.toRingHom.comp C = C.comp p.toRingHom :=
      RingHom.ext (MvPolynomial.map_C p.toRingHom)
    rw [hc, ← MvPolynomial.map_map, rename_eq_aeval]
    have hP : f.toRingHom ∘ P i = X ∘ Prod.mk i := funext fun d => MvPolynomial.map_X p.toRingHom (i, d)
    rw [hP, eval_map]
    rfl
  rw [he] at hm
  exact hm

/-- The coordinate algebra of the ordered family is finite over any affine chart
base. Each labelled coordinate is integral by the factorization through the finite
tautological quotient. Over the universal chart this is finiteness of the whole family. -/
theorem orderedSpectrumFibre_finite (p : ChartRing μ →ₐ[ℂ] R) :
    Module.Finite R (MvPolynomial (ι × Fin 2) R ⧸ orderedSpectrumFibreIdeal μ ι p) := by
  let A := MvPolynomial (ι × Fin 2) R
  let J := orderedSpectrumFibreIdeal μ ι p
  let B := A ⧸ J
  let L := (chartFamilyEquiv μ p).1
  let t : A →ₐ[R] B := Ideal.Quotient.mkₐ R J
  let : Module.Finite R (MvPolynomial (Fin 2) R ⧸ L) :=
    Module.Finite.of_basis (Module.Basis.mk (chartFamilyEquiv μ p).2.1 (chartFamilyEquiv μ p).2.2.ge)
  have hInt (v : ι × Fin 2) : IsIntegral R (t (X v)) := by
    let r : MvPolynomial (Fin 2) R →ₐ[R] A := rename (Prod.mk v.1)
    let q := Ideal.quotientMapₐ J r (chartFamilyIdeal_le_comap_orderedSpectrumFibreIdeal p v.1)
    have h := (IsIntegral.of_finite R (Ideal.Quotient.mk L (X v.2))).map q
    change IsIntegral R (t (r (X v.2))) at h
    rw [show r (X v.2) = X (v.1, v.2) from rename_X _ _] at h
    exact h
  let S := Algebra.adjoin R (Set.range fun v : ι × Fin 2 => t (X v))
  let : Module.Finite R S := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range _) (by rintro _ ⟨v, rfl⟩; exact hInt v)
  have htop : S = ⊤ := by
    change Algebra.adjoin R (Set.range (t ∘ X)) = ⊤
    rw [Set.range_comp, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X,
      Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mk_surjective
  exact Module.Finite.of_surjective S.val.toLinearMap (fun y => ⟨⟨y, by rw [htop]; trivial⟩, rfl⟩)

end Family

set_option maxSynthPendingDepth 4 in
/-- The closed points of a fixed fibre are the ordered enumerations of its
cycle, as in Haiman, Definition 3.2.4. -/
theorem orderedSpectrumFibreIdeal_le_ker_iff (p : ChartRing μ →ₐ[ℂ] ℂ)
    (P : ι → Fin 2 → ℂ) :
    orderedSpectrumFibreIdeal μ ι p ≤ RingHom.ker (aeval fun j : ι × Fin 2 => P j.1 j.2).toRingHom ↔
      HasOrderedSpectrum (chartFamilyEquiv μ p).1 P := by
  let w := chartHomEquiv μ p
  let t : MvPolynomial (ι × Fin 2) ℂ →ₐ[ℂ] ℂ := aeval (fun v => P v.1 v.2)
  let f : OrderedChartRing μ ι →ₐ[ℂ] ℂ := t.comp (mapAlgHom p)
  let z := orderedChartCoordinates μ ι
  have hz : f ∘ z.1 = w.1 := by
    funext v
    change t (MvPolynomial.map p.toRingHom (C (Ideal.Quotient.mk _ (X v)))) = p (Ideal.Quotient.mk _ (X v))
    rw [MvPolynomial.map_C, aeval_C]
    rfl
  have hcoords : (fun i => f.toRingHom ∘ orderedChartPoints μ ι i) = P := by
    funext i d
    change t (MvPolynomial.map p.toRingHom (X (i, d))) = P i d
    rw [MvPolynomial.map_X, aeval_X]
  have hf : Function.Surjective f.toRingHom := fun c => ⟨_, f.commutes c⟩
  have hr : (RingHom.ker f.toRingHom).IsRadical := (RingHom.ker_isPrime _).isRadical
  change (orderedChartSpectrumIdeal μ ι).radical.map (mapAlgHom p) ≤ RingHom.ker t.toRingHom ↔ _
  rw [Ideal.map_le_iff_le_comap]
  change (orderedChartSpectrumIdeal μ ι).radical ≤ RingHom.ker f.toRingHom ↔ _
  rw [hr.radical_le_iff, RingHom.ker_eq_comap_bot, ← Ideal.map_le_iff_le_comap, ← eq_bot_iff,
    show orderedChartSpectrumIdeal μ ι = spectrumIdeal z.1 z.2 (orderedChartPoints μ ι) from rfl,
    map_spectrumIdeal_of_surjective f.toRingHom hf z.2 (orderedChartPoints μ ι),
    spectrumIdeal_eq_bot_iff, hcoords]
  have hw : (⟨f ∘ z.1, z.2.map f.toRingHom⟩ : {u : ChartVar μ → ℂ // IsChartPoint μ u}) = w :=
    Subtype.ext hz
  have he := congrArg (fun u : {u : ChartVar μ → ℂ // IsChartPoint μ u} =>
    ∀ b, (ChartBasis.ev u.2 b).charpoly = orderedPolynomial P b) hw
  exact he.to_iff.trans (hasOrderedSpectrum_pointIdeal_iff w.2 P).symm

/-- If chart traces equal sums of evaluations on a labelled tuple, evaluation at that tuple kills
the ordered fibre ideal. -/
private theorem orderedSpectrumFibreIdeal_le_ker_of_trace (p : ChartRing μ →ₐ[ℂ] ℂ)
    (P : ι → Fin 2 → ℂ)
    (hP : ∀ b, (ChartBasis.ev (chartHomEquiv μ p).2 b).trace = ∑ i, eval (P i) b) :
    orderedSpectrumFibreIdeal μ ι p ≤ RingHom.ker (aeval fun j : ι × Fin 2 => P j.1 j.2).toRingHom :=
  (orderedSpectrumFibreIdeal_le_ker_iff p P).mpr <|
    (hasOrderedSpectrum_pointIdeal_iff _ P).mpr ((charpoly_eq_iff_trace_eq _ P).mpr hP)

/-- The support cycle can be enumerated on any label set of the correct cardinality. -/
theorem exists_orderedTrace_of_card (p : ChartRing μ →ₐ[ℂ] ℂ)
    (hc : Fintype.card ι = Fintype.card (Cell μ)) :
    ∃ P : ι → Fin 2 → ℂ, ∀ b,
      (ChartBasis.ev (chartHomEquiv μ p).2 b).trace = ∑ i, eval (P i) b := by
  obtain ⟨Q, hQ⟩ := exists_orderedTrace (chartHomEquiv μ p).2
  let e := Fintype.equivOfCardEq hc
  exact ⟨Q ∘ e, fun b => (hQ b).trans (e.sum_comp (fun i => eval (Q i) b)).symm⟩

/-- Enumerating the cycle gives a complex point of the fibre with the usual
number of labels. -/
theorem orderedSpectrumFibreIdeal_ne_top_of_card (p : ChartRing μ →ₐ[ℂ] ℂ)
    (hc : Fintype.card ι = Fintype.card (Cell μ)) : orderedSpectrumFibreIdeal μ ι p ≠ ⊤ := by
  obtain ⟨P, hP⟩ := exists_orderedTrace_of_card p hc
  let t : MvPolynomial (ι × Fin 2) ℂ →ₐ[ℂ] ℂ := aeval (fun v => P v.1 v.2)
  exact ne_top_of_le_ne_top (RingHom.ker_isPrime t.toRingHom).ne_top
    (orderedSpectrumFibreIdeal_le_ker_of_trace p P hP)

/-- The contraction to any one label is contained in the radical of the
original ideal. Every point in the cycle can occupy that label. -/
theorem comap_orderedSpectrumFibreIdeal_le_chartFamilyIdeal_radical
    (p : ChartRing μ →ₐ[ℂ] ℂ) (hc : Fintype.card ι = Fintype.card (Cell μ)) (i : ι) :
    (orderedSpectrumFibreIdeal μ ι p).comap (rename (Prod.mk i)) ≤ (chartFamilyEquiv μ p).1.radical := by
  classical
  intro a ha
  obtain ⟨P, hP⟩ := exists_orderedTrace_of_card p hc
  have hz (j : ι) : eval (P j) a = 0 := by
    let e := Equiv.swap i j
    let Q := P ∘ e
    have hQ (b : MvPolynomial (Fin 2) ℂ) :
        (ChartBasis.ev (chartHomEquiv μ p).2 b).trace = ∑ k, eval (Q k) b :=
      (hP b).trans (Equiv.sum_comp e (fun k => eval (P k) b)).symm
    have hm := orderedSpectrumFibreIdeal_le_ker_of_trace p Q hQ ha
    change aeval (fun v : ι × Fin 2 => Q v.1 v.2) (rename (Prod.mk i) a) = 0 at hm
    rw [aeval_rename] at hm
    change eval (Q i) a = 0 at hm
    simpa only [Q, e, Function.comp_apply, Equiv.swap_apply_left] using hm
  have hspec := (hasOrderedSpectrum_pointIdeal_iff (chartHomEquiv μ p).2 P).mpr
    ((charpoly_eq_iff_trace_eq (chartHomEquiv μ p).2 P).mpr hP)
  exact (hspec.mem_radical_iff_eval_eq_zero a).mpr hz

/-- A reduced finite subscheme is recovered by contracting its fibre ideal to
the two coordinates of any one ordered label. -/
theorem comap_orderedSpectrumFibreIdeal_eq_of_isRadical
    (p : ChartRing μ →ₐ[ℂ] ℂ) (hc : Fintype.card ι = Fintype.card (Cell μ)) (i : ι)
    (hp : (chartFamilyEquiv μ p).1.IsRadical) :
    (orderedSpectrumFibreIdeal μ ι p).comap (rename (Prod.mk i)) = (chartFamilyEquiv μ p).1 := by
  refine le_antisymm ?_ (chartFamilyIdeal_le_comap_orderedSpectrumFibreIdeal p i)
  simpa only [hp.radical] using comap_orderedSpectrumFibreIdeal_le_chartFamilyIdeal_radical p hc i

/-- Containment of fibre ideals forces equality of the original plane ideals of
the same colength once the contained fibre recovers its plane ideal. The length
comparison takes place in the tautological plane quotients. -/
theorem chartFamilyIdeal_eq_of_orderedSpectrumFibreIdeal_le {ν : YoungDiagram}
    (p : ChartRing μ →ₐ[ℂ] ℂ) (q : ChartRing ν →ₐ[ℂ] ℂ) (i : ι)
    (hc : Fintype.card (Cell μ) = Fintype.card (Cell ν))
    (hq : (orderedSpectrumFibreIdeal ν ι q).comap (rename (Prod.mk i)) = (chartFamilyEquiv ν q).1)
    (hle : orderedSpectrumFibreIdeal μ ι p ≤ orderedSpectrumFibreIdeal ν ι q) :
    (chartFamilyEquiv μ p).1 = (chartFamilyEquiv ν q).1 := by
  let L := chartFamilyEquiv μ p
  let M := chartFamilyEquiv ν q
  let bL : Module.Basis (Cell μ) ℂ (MvPolynomial (Fin 2) ℂ ⧸ L.1) :=
    Module.Basis.mk L.2.1 L.2.2.ge
  let bM : Module.Basis (Cell ν) ℂ (MvPolynomial (Fin 2) ℂ ⧸ M.1) :=
    Module.Basis.mk M.2.1 M.2.2.ge
  let : Module.Finite ℂ (MvPolynomial (Fin 2) ℂ ⧸ L.1) := Module.Finite.of_basis bL
  have h : L.1 ≤ M.1 := (chartFamilyIdeal_le_comap_orderedSpectrumFibreIdeal p i).trans
    ((Ideal.comap_mono hle).trans (le_of_eq hq))
  apply ideal_eq_of_le_of_finrank_eq (K := ℂ) h
  rw [Module.finrank_eq_card_basis bL, Module.finrank_eq_card_basis bM, hc]

/-- A complex chart family with no cells has the unit plane ideal. -/
private theorem chartFamilyIdeal_eq_top_of_card_eq_zero {ρ : YoungDiagram}
    (p : ChartRing ρ →ₐ[ℂ] ℂ) (hc : Fintype.card (Cell ρ) = 0) :
    (chartFamilyEquiv ρ p).1 = ⊤ := by
  let J := (chartFamilyEquiv ρ p).1
  let _ := Fintype.card_eq_zero_iff.mp hc
  have h : Ideal.Quotient.mk J 1 = 0 :=
    (chartFamilyEquiv ρ p).2.basis.repr.injective (Subsingleton.elim _ _)
  exact Ideal.eq_top_of_isUnit_mem J (Ideal.Quotient.eq_zero_iff_mem.mp h) isUnit_one

/-- For matching numbers of labels and cells, containment of ordered fibre ideals forces equality
of the plane ideals when a single-label contraction recovers the second plane ideal. -/
private theorem chartFamilyIdeal_eq_of_orderedSpectrumFibreIdeal_le_of_card {ν : YoungDiagram}
    (p : ChartRing μ →ₐ[ℂ] ℂ) (q : ChartRing ν →ₐ[ℂ] ℂ)
    (hμ : Fintype.card ι = Fintype.card (Cell μ)) (hν : Fintype.card ι = Fintype.card (Cell ν))
    (hq : Nonempty ι → ∃ i : ι,
      (orderedSpectrumFibreIdeal ν ι q).comap (rename (Prod.mk i)) = (chartFamilyEquiv ν q).1)
    (hle : orderedSpectrumFibreIdeal μ ι p ≤ orderedSpectrumFibreIdeal ν ι q) :
    (chartFamilyEquiv μ p).1 = (chartFamilyEquiv ν q).1 := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    rw [chartFamilyIdeal_eq_top_of_card_eq_zero p (hμ.symm.trans (Fintype.card_of_isEmpty)),
      chartFamilyIdeal_eq_top_of_card_eq_zero q (hν.symm.trans (Fintype.card_of_isEmpty))]
  | inr h =>
    obtain ⟨i, hi⟩ := hq h
    exact chartFamilyIdeal_eq_of_orderedSpectrumFibreIdeal_le p q i (hμ.symm.trans hν) hi hle

section Product

open Algebra.TensorProduct

variable {κ : Type*}

section FamilyProduct

variable {R : Type*} [CommRing R]

/-- Identifies the tensor product of the two labelled plane coordinate rings with the coordinate
ring on their disjoint union of labels. -/
private def orderedPlaneProductEquiv (R ι κ : Type*) [CommRing R] :
    MvPolynomial (ι × Fin 2) R ⊗[R] MvPolynomial (κ × Fin 2) R ≃ₐ[R]
      MvPolynomial ((ι ⊕ κ) × Fin 2) R :=
  (tensorEquivSum R (ι × Fin 2) (κ × Fin 2) R).trans
    (renameEquiv R (Equiv.sumProdDistrib ι κ (Fin 2)).symm)

omit [Fintype ι] in
/-- In the combined plane coordinate ring the first tensor factor uses exactly the left labels. -/
private theorem orderedPlaneProductEquiv_comp_left :
    (orderedPlaneProductEquiv R ι κ).toAlgHom.comp includeLeft =
      rename (fun v => (Sum.inl v.1, v.2)) := by
  apply MvPolynomial.algHom_ext
  intro v
  change (orderedPlaneProductEquiv R ι κ) (X v ⊗ₜ[R] 1) = _
  simp [orderedPlaneProductEquiv]

omit [Fintype ι] in
/-- In the combined plane coordinate ring the second tensor factor uses exactly the right labels. -/
private theorem orderedPlaneProductEquiv_comp_right :
    (orderedPlaneProductEquiv R ι κ).toAlgHom.comp includeRight =
      rename (fun v => (Sum.inr v.1, v.2)) := by
  apply MvPolynomial.algHom_ext
  intro v
  change (orderedPlaneProductEquiv R ι κ) (1 ⊗ₜ[R] X v) = _
  simp [orderedPlaneProductEquiv]

variable {ν : YoungDiagram} [Fintype κ]

variable [Algebra ℂ R]

/-- Under the coordinate identification the tensor-product ideal becomes the sum of the two ordered
fibre ideals in the joint label variables. -/
private theorem map_productIdeal_eq_orderedSpectrumFibreProductIdeal
    (p : ChartRing μ →ₐ[ℂ] R) (q : ChartRing ν →ₐ[ℂ] R) :
    (productIdeal (orderedSpectrumFibreIdeal μ ι p) (orderedSpectrumFibreIdeal ν κ q)).map
      (orderedPlaneProductEquiv R ι κ).toAlgHom = orderedSpectrumFibreProductIdeal ι κ p q := by
  rw [productIdeal, Ideal.map_sup, Ideal.map_mapₐ, Ideal.map_mapₐ,
    orderedPlaneProductEquiv_comp_left, orderedPlaneProductEquiv_comp_right]

/-- The coordinate ring of the product fibre in the common polynomial ring is
the tensor product of the two fibre coordinate rings. -/
def orderedSpectrumFibreProductQuotientEquiv
    (p : ChartRing μ →ₐ[ℂ] R) (q : ChartRing ν →ₐ[ℂ] R) :
    (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p q) ≃ₐ[R]
      (MvPolynomial (ι × Fin 2) R ⧸ orderedSpectrumFibreIdeal μ ι p) ⊗[R]
        (MvPolynomial (κ × Fin 2) R ⧸ orderedSpectrumFibreIdeal ν κ q) :=
  (Ideal.quotientEquivAlg _ _ (orderedPlaneProductEquiv R ι κ)
    (map_productIdeal_eq_orderedSpectrumFibreProductIdeal p q).symm).symm.trans
      (productIdealQuotientEquiv (orderedSpectrumFibreIdeal μ ι p) (orderedSpectrumFibreIdeal ν κ q))

/-- Under the identification of the common ordered plane with the tensor product, a decomposable
polynomial restricts to the tensor of its two fibre classes. -/
private theorem orderedSpectrumFibreProductQuotientEquiv_mk_tensor
    (p : ChartRing μ →ₐ[ℂ] R) (q : ChartRing ν →ₐ[ℂ] R)
    (a : MvPolynomial (ι × Fin 2) R) (b : MvPolynomial (κ × Fin 2) R) :
    orderedSpectrumFibreProductQuotientEquiv p q
      (Ideal.Quotient.mk _ (orderedPlaneProductEquiv R ι κ (a ⊗ₜ[R] b))) =
        Ideal.Quotient.mk _ a ⊗ₜ[R] Ideal.Quotient.mk _ b := by
  let L := orderedSpectrumFibreIdeal μ ι p
  let M := orderedSpectrumFibreIdeal ν κ q
  let J := orderedSpectrumFibreProductIdeal ι κ p q
  let e := orderedPlaneProductEquiv R ι κ
  let E := Ideal.quotientEquivAlg (productIdeal (K := R) L M) J e
    (map_productIdeal_eq_orderedSpectrumFibreProductIdeal (ι := ι) (κ := κ) p q).symm
  let x := a ⊗ₜ[R] b
  have hx : E (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk J (e x) := rfl
  change (productIdealQuotientEquiv (K := R) L M) (E.symm (Ideal.Quotient.mk J (e x))) = _
  rw [← hx, E.symm_apply_apply, productIdealQuotientEquiv_mk]
  rfl

/-- A coordinate in the first block restricts to its class in the first fibre tensored with the
unit of the second. -/
theorem orderedSpectrumFibreProductQuotientEquiv_inl
    (p : ChartRing μ →ₐ[ℂ] R) (q : ChartRing ν →ₐ[ℂ] R) (i : ι) (d : Fin 2) :
    orderedSpectrumFibreProductQuotientEquiv p q (Ideal.Quotient.mk _ (X (Sum.inl i, d))) =
      Ideal.Quotient.mk _ (X (i, d)) ⊗ₜ[R] (1 : MvPolynomial (κ × Fin 2) R ⧸ _) := by
  have hx : orderedPlaneProductEquiv R ι κ (X (i, d) ⊗ₜ[R] 1) = X (Sum.inl i, d) := by
    simp [orderedPlaneProductEquiv]
  simpa only [hx, map_one] using
    orderedSpectrumFibreProductQuotientEquiv_mk_tensor p q (X (i, d)) (1 : MvPolynomial (κ × Fin 2) R)

/-- A coordinate in the second block restricts to the unit of the first fibre tensored with its
class in the second. -/
theorem orderedSpectrumFibreProductQuotientEquiv_inr
    (p : ChartRing μ →ₐ[ℂ] R) (q : ChartRing ν →ₐ[ℂ] R) (i : κ) (d : Fin 2) :
    orderedSpectrumFibreProductQuotientEquiv p q (Ideal.Quotient.mk _ (X (Sum.inr i, d))) =
      (1 : MvPolynomial (ι × Fin 2) R ⧸ _) ⊗ₜ[R] Ideal.Quotient.mk _ (X (i, d)) := by
  have hx : orderedPlaneProductEquiv R ι κ (1 ⊗ₜ[R] X (i, d)) = X (Sum.inr i, d) := by
    simp [orderedPlaneProductEquiv]
  simpa only [hx, map_one] using
    orderedSpectrumFibreProductQuotientEquiv_mk_tensor p q (1 : MvPolynomial (ι × Fin 2) R) (X (i, d))

/-- The product of two ordered families is finite over their common affine base.
The ordered-block coordinate identification exhibits it as the tensor product of
two finite algebras, with no flatness hypothesis on either family. -/
theorem orderedSpectrumFibreProduct_finite {κ : Type*} [Fintype κ] {ν : YoungDiagram}
    (p : ChartRing μ →ₐ[ℂ] R) (q : ChartRing ν →ₐ[ℂ] R) :
    Module.Finite R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p q) := by
  let := orderedSpectrumFibre_finite (ι := ι) p
  let := orderedSpectrumFibre_finite (ι := κ) q
  exact Module.Finite.equiv (orderedSpectrumFibreProductQuotientEquiv p q).symm.toLinearEquiv

end FamilyProduct

variable {ν : YoungDiagram} [Fintype κ]

/-- The length of the ordered product fibre is the product of the fibre lengths. -/
theorem orderedSpectrumFibreProduct_finrank
    (p : ChartRing μ →ₐ[ℂ] ℂ) (q : ChartRing ν →ₐ[ℂ] ℂ) :
    Module.finrank ℂ (MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ ⧸ orderedSpectrumFibreProductIdeal ι κ p q) =
      Module.finrank ℂ (MvPolynomial (ι × Fin 2) ℂ ⧸ orderedSpectrumFibreIdeal μ ι p) *
        Module.finrank ℂ (MvPolynomial (κ × Fin 2) ℂ ⧸ orderedSpectrumFibreIdeal ν κ q) :=
  (orderedSpectrumFibreProductQuotientEquiv p q).toLinearEquiv.finrank_eq.trans
    Module.finrank_tensorProduct

/-- Containment of the ordered product fibres reduces to containment in each
factor, provided the contained product has nonempty factors. -/
theorem orderedSpectrumFibreProductIdeal_le_iff {μ' ν' : YoungDiagram}
    (p : ChartRing μ →ₐ[ℂ] ℂ) (q : ChartRing ν →ₐ[ℂ] ℂ)
    (p' : ChartRing μ' →ₐ[ℂ] ℂ) (q' : ChartRing ν' →ₐ[ℂ] ℂ)
    (hp : orderedSpectrumFibreIdeal μ' ι p' ≠ ⊤) (hq : orderedSpectrumFibreIdeal ν' κ q' ≠ ⊤) :
    orderedSpectrumFibreProductIdeal ι κ p q ≤ orderedSpectrumFibreProductIdeal ι κ p' q' ↔
      orderedSpectrumFibreIdeal μ ι p ≤ orderedSpectrumFibreIdeal μ' ι p' ∧
        orderedSpectrumFibreIdeal ν κ q ≤ orderedSpectrumFibreIdeal ν' κ q' := by
  let E := (orderedPlaneProductEquiv ℂ ι κ).toRingEquiv.idealComapOrderIso.symm
  rw [← map_productIdeal_eq_orderedSpectrumFibreProductIdeal p q,
    ← map_productIdeal_eq_orderedSpectrumFibreProductIdeal p' q']
  change E _ ≤ E _ ↔ _
  rw [E.le_iff_le]
  exact productIdeal_le_iff hp hq

end Product

section Containment

open Algebra.TensorProduct

variable {ν lam : YoungDiagram} {κ : Type*} [Fintype κ]
variable (e : Cell lam ≃ Cell μ ⊕ Cell ν)

/-- Comaximality gives one polynomial equal to zero on the first universal block and one on the
second, with the same congruences after specialization. -/
private theorem exists_specialized_selector (p : DisjointUnionChart e →ₐ[ℂ] ℂ) :
    ∃ a : MvPolynomial (Fin 2) (DisjointUnionChart e),
      a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).1 ∧
      1 - a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).2 ∧
      MvPolynomial.map p.toRingHom a ∈ (disjointUnionFactors e p).1 ∧
      1 - MvPolynomial.map p.toRingHom a ∈ (disjointUnionFactors e p).2 := by
  obtain ⟨a, ha, hb⟩ := exists_disjointUnionChart_selector e
  have he := disjointUnionFactors_map e (AlgHom.id ℂ (DisjointUnionChart e)) p
  rw [AlgHom.comp_id] at he
  refine ⟨a, ha, hb, ?_, ?_⟩
  · rw [he]
    exact Ideal.mem_map_of_mem _ ha
  · rw [he, ← map_one (MvPolynomial.map p.toRingHom), ← map_sub]
    exact Ideal.mem_map_of_mem _ hb

include e in
set_option maxSynthPendingDepth 4 in
/-- A disjoint union contains the product of its isospectral fibres. Each point
can be supplied in its own chart. This is the reverse implication of the affine
containment criterion, including for nonreduced inputs. -/
theorem orderedSpectrumFibreIdeal_le_product_of_eq_inf
    (p : ChartRing lam →ₐ[ℂ] ℂ) (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hc : IsCoprime (chartFamilyEquiv μ p₁).1 (chartFamilyEquiv ν p₂).1)
    (he : (chartFamilyEquiv lam p).1 = (chartFamilyEquiv μ p₁).1 ⊓ (chartFamilyEquiv ν p₂).1) :
    orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂ := by
  obtain ⟨f, hf, hfac⟩ := exists_disjointUnionChart_of_eq_inf e p₁ p₂ p hc he
  obtain ⟨a, ha, hb, ha₀, hb₀⟩ := exists_specialized_selector e f
  rw [hfac] at ha₀ hb₀
  have h := orderedSpectrumFibreIdeal_le_product_iff (ι := ι) (κ := κ) e f p₁ p₂ a ha hb
    (Ideal.le_radical ha₀) (Ideal.le_radical hb₀)
  let q := f.comp (IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e))
  let q₁ : ChartRing μ →ₐ[ℂ] ℂ := q.comp includeLeft
  let q₂ : ChartRing ν →ₐ[ℂ] ℂ := q.comp includeRight
  change ((chartFamilyEquiv μ q₁).1, (chartFamilyEquiv ν q₂).1) = _ at hfac
  have h₁ : q₁ = p₁ := (chartFamilyEquiv μ).injective (Subtype.ext (congrArg Prod.fst hfac))
  have h₂ : q₂ = p₂ := (chartFamilyEquiv ν).injective (Subtype.ext (congrArg Prod.snd hfac))
  rw [← hf]
  apply h.mpr
  change orderedSpectrumFibreProductIdeal ι κ q₁ q₂ ≤ _
  rw [h₁, h₂]

set_option maxSynthPendingDepth 4 in
/-- A containment of fixed fibres supplies the disjoint splitting required in
Step 5. An ordered point in the product gives an ordered spectrum of the output.
Haiman's disjoint-block splitting then gives the prescribed radicals and
colengths, and each factor belongs to a monomial-basis chart. -/
theorem exists_disjointUnionChart_of_fibre_containment
    (p : ChartRing lam →ₐ[ℂ] ℂ) (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hc : IsCoprime (chartFamilyEquiv μ p₁).1 (chartFamilyEquiv ν p₂).1)
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν))
    (hle : orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂) :
    ∃ (μ' ν' : YoungDiagram) (e : Cell lam ≃ Cell μ' ⊕ Cell ν')
      (q : DisjointUnionChart e →ₐ[ℂ] ℂ),
      q.comp (disjointUnionChartHom e) = p ∧
      (disjointUnionFactors e q).1.radical = (chartFamilyEquiv μ p₁).1.radical ∧
      (disjointUnionFactors e q).2.radical = (chartFamilyEquiv ν p₂).1.radical ∧
      Fintype.card ι = Fintype.card (Cell μ') ∧ Fintype.card κ = Fintype.card (Cell ν') := by
  obtain ⟨P, hP⟩ := exists_orderedTrace_of_card p₁ hι
  obtain ⟨Q, hQ⟩ := exists_orderedTrace_of_card p₂ hκ
  have hP' := orderedSpectrumFibreIdeal_le_ker_of_trace p₁ P hP
  have hQ' := orderedSpectrumFibreIdeal_le_ker_of_trace p₂ Q hQ
  let T : MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ →ₐ[ℂ] ℂ := aeval (fun v => Sum.elim P Q v.1 v.2)
  have hprod : orderedSpectrumFibreProductIdeal ι κ p₁ p₂ ≤ RingHom.ker T.toRingHom := by
    rw [orderedSpectrumFibreProductIdeal, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    constructor
    · change orderedSpectrumFibreIdeal μ ι p₁ ≤
          RingHom.ker (T.comp (rename (fun v => (Sum.inl v.1, v.2)))).toRingHom
      rw [aeval_comp_rename]
      exact hP'
    · change orderedSpectrumFibreIdeal ν κ p₂ ≤
          RingHom.ker (T.comp (rename (fun v => (Sum.inr v.1, v.2)))).toRingHom
      rw [aeval_comp_rename]
      exact hQ'
  have h := (orderedSpectrumFibreIdeal_le_ker_iff p (Sum.elim P Q)).mp (hle.trans hprod)
  have hL := (orderedSpectrumFibreIdeal_le_ker_iff p₁ P).mp hP'
  have hM := (orderedSpectrumFibreIdeal_le_ker_iff p₂ Q).mp hQ'
  obtain ⟨L, M, he, hc', hL', hM', hradL, hradM⟩ := h.exists_split_with_radicals hL hM hc
  let : Module.Finite ℂ (MvPolynomial (Fin 2) ℂ ⧸ L) := hL'.finite
  let : Module.Finite ℂ (MvPolynomial (Fin 2) ℂ ⧸ M) := hM'.finite
  obtain ⟨μ', bL⟩ := exists_monomialBasisOf L
  obtain ⟨ν', bM⟩ := exists_monomialBasisOf M
  have hcard {ρ : YoungDiagram} {J : Ideal (MvPolynomial (Fin 2) ℂ)} (b : MonomialBasisOf ρ J) :
      Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ J) = Fintype.card (Cell ρ) :=
    Module.finrank_eq_card_basis b.basis
  have hι' := hL'.finrank_eq.symm.trans (hcard bL)
  have hκ' := hM'.finrank_eq.symm.trans (hcard bM)
  let e : Cell lam ≃ Cell μ' ⊕ Cell ν' := Fintype.equivOfCardEq <| calc
    Fintype.card (Cell lam) = _ := (hcard (chartFamilyEquiv lam p).2).symm
    _ = Fintype.card (ι ⊕ κ) := h.finrank_eq
    _ = _ := by simp only [Fintype.card_sum, hι', hκ']
  let q₁ := (chartFamilyEquiv μ').symm ⟨L, bL⟩
  let q₂ := (chartFamilyEquiv ν').symm ⟨M, bM⟩
  have hq₁ : (chartFamilyEquiv μ' q₁).1 = L := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq₂ : (chartFamilyEquiv ν' q₂).1 = M := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  obtain ⟨q, hq, hfac⟩ := exists_disjointUnionChart_of_eq_inf e q₁ q₂ p
    (by rwa [hq₁, hq₂]) (by rwa [hq₁, hq₂])
  rw [hq₁, hq₂] at hfac
  exact ⟨μ', ν', e, q, hq, by rw [hfac]; exact hradL, by rw [hfac]; exact hradM, hι', hκ'⟩

set_option maxSynthPendingDepth 4 in
/-- On the affine charts of a prescribed splitting, the containment in Step 5
is equivalent to the output ideal being the intersection of the input ideals.
The input supports agree with the split supports, and the input points may be
given in other charts. Each input fibre must recover its plane ideal by
contraction to one label whenever its block is nonempty. -/
private theorem orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_recovery_or_empty
    {μ' ν' : YoungDiagram} (p : DisjointUnionChart e →ₐ[ℂ] ℂ)
    (p₁ : ChartRing μ' →ₐ[ℂ] ℂ) (p₂ : ChartRing ν' →ₐ[ℂ] ℂ)
    (hL : (disjointUnionFactors e p).1.radical = (chartFamilyEquiv μ' p₁).1.radical)
    (hM : (disjointUnionFactors e p).2.radical = (chartFamilyEquiv ν' p₂).1.radical)
    (hι : Fintype.card ι = Fintype.card (Cell μ'))
    (hκ : Fintype.card κ = Fintype.card (Cell ν'))
    (hc₁ : Fintype.card (Cell μ) = Fintype.card (Cell μ'))
    (hc₂ : Fintype.card (Cell ν) = Fintype.card (Cell ν'))
    (h₁ : Nonempty ι → ∃ i : ι,
      (orderedSpectrumFibreIdeal μ' ι p₁).comap (rename (Prod.mk i)) = (chartFamilyEquiv μ' p₁).1)
    (h₂ : Nonempty κ → ∃ j : κ,
      (orderedSpectrumFibreIdeal ν' κ p₂).comap (rename (Prod.mk j)) = (chartFamilyEquiv ν' p₂).1) :
    orderedSpectrumFibreIdeal lam (ι ⊕ κ) (p.comp (disjointUnionChartHom e)) ≤
      orderedSpectrumFibreProductIdeal ι κ p₁ p₂ ↔
    (chartFamilyEquiv lam (p.comp (disjointUnionChartHom e))).1 =
      (chartFamilyEquiv μ' p₁).1 ⊓ (chartFamilyEquiv ν' p₂).1 := by
  obtain ⟨a, ha, hb, ha₀, hb₀⟩ := exists_specialized_selector e p
  let a₀ := MvPolynomial.map p.toRingHom a
  have ha' : a₀ ∈ (chartFamilyEquiv μ' p₁).1.radical := hL ▸ Ideal.le_radical ha₀
  have hb' : 1 - a₀ ∈ (chartFamilyEquiv ν' p₂).1.radical := hM ▸ Ideal.le_radical hb₀
  constructor
  · intro h
    let q := p.comp (IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e))
    let q₁ : ChartRing μ →ₐ[ℂ] ℂ := q.comp includeLeft
    let q₂ : ChartRing ν →ₐ[ℂ] ℂ := q.comp includeRight
    have hm : orderedSpectrumFibreProductIdeal ι κ q₁ q₂ ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂ :=
      (orderedSpectrumFibreIdeal_le_product_iff e p p₁ p₂ a ha hb ha' hb').mp h
    obtain ⟨hl, hr⟩ := (orderedSpectrumFibreProductIdeal_le_iff q₁ q₂ p₁ p₂
      (orderedSpectrumFibreIdeal_ne_top_of_card p₁ hι) (orderedSpectrumFibreIdeal_ne_top_of_card p₂ hκ)).mp hm
    rw [chartFamilyEquiv_comp_disjointUnionChartHom]
    change (chartFamilyEquiv μ q₁).1 ⊓ (chartFamilyEquiv ν q₂).1 = _
    rw [chartFamilyIdeal_eq_of_orderedSpectrumFibreIdeal_le_of_card q₁ p₁ (hι.trans hc₁.symm) hι h₁ hl,
      chartFamilyIdeal_eq_of_orderedSpectrumFibreIdeal_le_of_card q₂ p₂ (hκ.trans hc₂.symm) hκ h₂ hr]
  · intro h
    have hsep : IsCoprime a₀ (1 - a₀) := ⟨1, 1, by simp⟩
    obtain ⟨n, hn⟩ := ha'
    obtain ⟨m, hm⟩ := hb'
    let e' := e.trans (Equiv.sumCongr (Fintype.equivOfCardEq hc₁) (Fintype.equivOfCardEq hc₂))
    exact orderedSpectrumFibreIdeal_le_product_of_eq_inf e' _ p₁ p₂ (isCoprime_of_mem hsep.pow hn hm) h

/-- The prescribed-splitting criterion with a chosen label in each input block. -/
theorem orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_recovery
    {μ' ν' : YoungDiagram} (p : DisjointUnionChart e →ₐ[ℂ] ℂ)
    (p₁ : ChartRing μ' →ₐ[ℂ] ℂ) (p₂ : ChartRing ν' →ₐ[ℂ] ℂ)
    (hL : (disjointUnionFactors e p).1.radical = (chartFamilyEquiv μ' p₁).1.radical)
    (hM : (disjointUnionFactors e p).2.radical = (chartFamilyEquiv ν' p₂).1.radical)
    (i : ι) (j : κ) (hι : Fintype.card ι = Fintype.card (Cell μ'))
    (hκ : Fintype.card κ = Fintype.card (Cell ν'))
    (hc₁ : Fintype.card (Cell μ) = Fintype.card (Cell μ'))
    (hc₂ : Fintype.card (Cell ν) = Fintype.card (Cell ν'))
    (h₁ : (orderedSpectrumFibreIdeal μ' ι p₁).comap (rename (Prod.mk i)) = (chartFamilyEquiv μ' p₁).1)
    (h₂ : (orderedSpectrumFibreIdeal ν' κ p₂).comap (rename (Prod.mk j)) = (chartFamilyEquiv ν' p₂).1) :
    orderedSpectrumFibreIdeal lam (ι ⊕ κ) (p.comp (disjointUnionChartHom e)) ≤
      orderedSpectrumFibreProductIdeal ι κ p₁ p₂ ↔
    (chartFamilyEquiv lam (p.comp (disjointUnionChartHom e))).1 =
      (chartFamilyEquiv μ' p₁).1 ⊓ (chartFamilyEquiv ν' p₂).1 :=
  orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_recovery_or_empty e p p₁ p₂ hL hM hι hκ hc₁ hc₂
    (fun _ => ⟨i, h₁⟩) (fun _ => ⟨j, h₂⟩)

/-- The fixed-fibre support criterion on these affine charts for reduced input
subschemes. -/
theorem orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_reduced
    {μ' ν' : YoungDiagram} (p : DisjointUnionChart e →ₐ[ℂ] ℂ)
    (p₁ : ChartRing μ' →ₐ[ℂ] ℂ) (p₂ : ChartRing ν' →ₐ[ℂ] ℂ)
    (hL : (disjointUnionFactors e p).1.radical = (chartFamilyEquiv μ' p₁).1.radical)
    (hM : (disjointUnionFactors e p).2.radical = (chartFamilyEquiv ν' p₂).1.radical)
    (i : ι) (j : κ) (hι : Fintype.card ι = Fintype.card (Cell μ'))
    (hκ : Fintype.card κ = Fintype.card (Cell ν'))
    (hc₁ : Fintype.card (Cell μ) = Fintype.card (Cell μ'))
    (hc₂ : Fintype.card (Cell ν) = Fintype.card (Cell ν'))
    (h₁ : (chartFamilyEquiv μ' p₁).1.IsRadical) (h₂ : (chartFamilyEquiv ν' p₂).1.IsRadical) :
    orderedSpectrumFibreIdeal lam (ι ⊕ κ) (p.comp (disjointUnionChartHom e)) ≤
      orderedSpectrumFibreProductIdeal ι κ p₁ p₂ ↔
    (chartFamilyEquiv lam (p.comp (disjointUnionChartHom e))).1 =
      (chartFamilyEquiv μ' p₁).1 ⊓ (chartFamilyEquiv ν' p₂).1 :=
  orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_recovery e p p₁ p₂ hL hM i j hι hκ hc₁ hc₂
    (comap_orderedSpectrumFibreIdeal_eq_of_isRadical p₁ hι i h₁)
    (comap_orderedSpectrumFibreIdeal_eq_of_isRadical p₂ hκ j h₂)

set_option maxSynthPendingDepth 4 in
/-- The affine support criterion of Step 5 at a triple with disjoint input
supports. The splitting is constructed from the containment itself. The only
extra input is contraction of each nonempty input fibre to its plane ideal. -/
theorem orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_input_recovery_or_empty
    (p : ChartRing lam →ₐ[ℂ] ℂ) (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hc : IsCoprime (chartFamilyEquiv μ p₁).1 (chartFamilyEquiv ν p₂).1)
    (hι : Fintype.card ι = Fintype.card (Cell μ))
    (hκ : Fintype.card κ = Fintype.card (Cell ν))
    (h₁ : Nonempty ι → ∃ i : ι,
      (orderedSpectrumFibreIdeal μ ι p₁).comap (rename (Prod.mk i)) = (chartFamilyEquiv μ p₁).1)
    (h₂ : Nonempty κ → ∃ j : κ,
      (orderedSpectrumFibreIdeal ν κ p₂).comap (rename (Prod.mk j)) = (chartFamilyEquiv ν p₂).1) :
    orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂ ↔
    (chartFamilyEquiv lam p).1 = (chartFamilyEquiv μ p₁).1 ⊓ (chartFamilyEquiv ν p₂).1 := by
  constructor
  · intro h
    obtain ⟨μ', ν', e, f, hf, hL, hM, hι', hκ'⟩ :=
      exists_disjointUnionChart_of_fibre_containment p p₁ p₂ hc hι hκ h
    rw [← hf] at h ⊢
    exact (orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_recovery_or_empty e f p₁ p₂ hL hM
      hι hκ (hι'.symm.trans hι) (hκ'.symm.trans hκ) h₁ h₂).mp h
  · intro he
    let I := (chartFamilyEquiv lam p).1
    let L := (chartFamilyEquiv μ p₁).1
    let M := (chartFamilyEquiv ν p₂).1
    let bI := (chartFamilyEquiv lam p).2.basis
    let bL := (chartFamilyEquiv μ p₁).2.basis
    let bM := (chartFamilyEquiv ν p₂).2.basis
    let : Module.Finite ℂ (MvPolynomial (Fin 2) ℂ ⧸ L) := Module.Finite.of_basis bL
    let : Module.Finite ℂ (MvPolynomial (Fin 2) ℂ ⧸ M) := Module.Finite.of_basis bM
    have hcard : Fintype.card (Cell lam) = Fintype.card (Cell μ ⊕ Cell ν) := by
      calc
        _ = Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) := (Module.finrank_eq_card_basis bI).symm
        _ = Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ L ⊓ M) := by rw [show I = L ⊓ M from he]
        _ = Module.finrank ℂ ((MvPolynomial (Fin 2) ℂ ⧸ L) × (MvPolynomial (Fin 2) ℂ ⧸ M)) :=
          (quotientInfAlgEquiv ℂ L M hc).toLinearEquiv.finrank_eq
        _ = _ := by rw [Module.finrank_prod, Module.finrank_eq_card_basis bL,
          Module.finrank_eq_card_basis bM, Fintype.card_sum]
    exact orderedSpectrumFibreIdeal_le_product_of_eq_inf (Fintype.equivOfCardEq hcard) p p₁ p₂ hc he

/-- The affine criterion when recovery is supplied at a chosen label in each input block. -/
theorem orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_input_recovery
    (p : ChartRing lam →ₐ[ℂ] ℂ) (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hc : IsCoprime (chartFamilyEquiv μ p₁).1 (chartFamilyEquiv ν p₂).1)
    (i : ι) (j : κ) (hι : Fintype.card ι = Fintype.card (Cell μ))
    (hκ : Fintype.card κ = Fintype.card (Cell ν))
    (h₁ : (orderedSpectrumFibreIdeal μ ι p₁).comap (rename (Prod.mk i)) = (chartFamilyEquiv μ p₁).1)
    (h₂ : (orderedSpectrumFibreIdeal ν κ p₂).comap (rename (Prod.mk j)) = (chartFamilyEquiv ν p₂).1) :
    orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂ ↔
    (chartFamilyEquiv lam p).1 = (chartFamilyEquiv μ p₁).1 ⊓ (chartFamilyEquiv ν p₂).1 :=
  orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_input_recovery_or_empty p p₁ p₂ hc hι hκ
    (fun _ => ⟨i, h₁⟩) (fun _ => ⟨j, h₂⟩)

/-- The affine support criterion at disjoint reduced inputs, with the output
and the two inputs given in arbitrary monomial-basis charts. -/
theorem orderedSpectrumFibreIdeal_le_product_iff_eq_inf_for_reduced_inputs
    (p : ChartRing lam →ₐ[ℂ] ℂ) (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hc : IsCoprime (chartFamilyEquiv μ p₁).1 (chartFamilyEquiv ν p₂).1)
    (i : ι) (j : κ) (hι : Fintype.card ι = Fintype.card (Cell μ))
    (hκ : Fintype.card κ = Fintype.card (Cell ν))
    (h₁ : (chartFamilyEquiv μ p₁).1.IsRadical) (h₂ : (chartFamilyEquiv ν p₂).1.IsRadical) :
    orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂ ↔
    (chartFamilyEquiv lam p).1 = (chartFamilyEquiv μ p₁).1 ⊓ (chartFamilyEquiv ν p₂).1 :=
  orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_input_recovery p p₁ p₂ hc i j hι hκ
    (comap_orderedSpectrumFibreIdeal_eq_of_isRadical p₁ hι i h₁)
    (comap_orderedSpectrumFibreIdeal_eq_of_isRadical p₂ hκ j h₂)

end Containment

end

end UnionCorr.Isospectral
