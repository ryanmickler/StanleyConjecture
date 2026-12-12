import StanleyConj.UnionIsospectralFibre
import StanleyConj.UnionMultisymmetric

/-!
# Invariant functions on affine isospectral families

The trace equations specialize every multisymmetric power sum to a base scalar.
Averaging a polynomial lift expresses fixed functions in terms of these traces,
including after nonflat base change. For the multisymmetric generators over a
ring containing the rationals, see [Vaccarino, Theorem 1](https://arxiv.org/abs/math/0405490).
-/

open MvPolynomial Matrix
open scoped TensorProduct

namespace UnionCorr.Isospectral

noncomputable section

variable {μ : YoungDiagram} {ι : Type*} [Fintype ι]

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 500000 in
/-- Renaming the ordered labels preserves the scheme-theoretic ordered family after any affine base change. -/
theorem map_rename_orderedSpectrumFibreIdeal {R : Type*} [CommRing R] [Algebra ℂ R] {κ : Type*} [Fintype κ] (e : ι ≃ κ)
    (p : ChartRing μ →ₐ[ℂ] R) :
    (orderedSpectrumFibreIdeal μ ι p).map (rename (e.prodCongr (Equiv.refl (Fin 2)))) =
      orderedSpectrumFibreIdeal μ κ p := by
  let E := e.prodCongr (Equiv.refl (Fin 2))
  let r := (renameEquiv (ChartRing μ) E).toRingEquiv.toRingHom
  let s := (renameEquiv R E).toRingEquiv.toRingHom
  have hr : Function.Surjective r := (renameEquiv (ChartRing μ) E).surjective
  let z := orderedChartCoordinates μ ι
  let w := orderedChartCoordinates μ κ
  have hz : (⟨r ∘ z.1, z.2.map r⟩ : {u : ChartVar μ → OrderedChartRing μ κ //
      IsChartPoint μ u}) = w := by
    apply Subtype.ext
    funext v
    change rename E (C (Ideal.Quotient.mk (chartIdeal μ) (X v))) = C _
    rw [rename_C]
  have hP : (fun i => r ∘ orderedChartPoints μ ι i) = orderedChartPoints μ κ ∘ e := by
    funext i d
    change rename E (X (i, d)) = X (e i, d)
    exact rename_X _ _
  have hi : (orderedChartSpectrumIdeal μ ι).map r = orderedChartSpectrumIdeal μ κ := by
    rw [map_spectrumIdeal_of_surjective r hr z.2 (orderedChartPoints μ ι), hP]
    change spectrumIdeal _ (⟨r ∘ z.1, z.2.map r⟩ :
      {u : ChartVar μ → OrderedChartRing μ κ // IsChartPoint μ u}).2 _ = _
    rw [hz]
    have h (g : MvPolynomial (Fin 2) (OrderedChartRing μ κ)) :
        orderedPolynomial (orderedChartPoints μ κ ∘ e) g =
          orderedPolynomial (orderedChartPoints μ κ) g :=
      e.prod_comp (fun i => Polynomial.X - Polynomial.C (eval (orderedChartPoints μ κ i) g))
    simp only [orderedChartSpectrumIdeal, spectrumIdeal, h]
  have hcomp : s.comp (MvPolynomial.map p.toRingHom) = (MvPolynomial.map p.toRingHom).comp r :=
    (MvPolynomial.map_comp_rename p.toRingHom E).symm
  change ((orderedChartSpectrumIdeal μ ι).radical.map (MvPolynomial.map p.toRingHom)).map s =
    (orderedChartSpectrumIdeal μ κ).radical.map (MvPolynomial.map p.toRingHom)
  rw [Ideal.map_map, hcomp, ← Ideal.map_map, Ideal.map_radical_of_surjective hr, hi]
  intro x hx
  have he : r x = 0 := hx
  exact ((renameEquiv (ChartRing μ) E).injective (he.trans (map_zero r).symm)) ▸
    (orderedChartSpectrumIdeal μ ι).zero_mem

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1000000 in
/-- Over any affine complex base, the power sum of a plane monomial in the
ordered coordinates equals its multiplication trace in the Hilbert family,
viewed as a scalar in the ordered algebra. This specializes the universal
trace relation even when the new base has nilpotents. For the geometric
description of the underlying cycle, see
[Haiman, Proposition 3.2.3](https://arxiv.org/pdf/math/0010246v2#page=9). -/
theorem orderedSpectrumFibre_powerSum_eq_trace {R : Type*} [CommRing R] [Algebra ℂ R] (p : ChartRing μ →ₐ[ℂ] R) (d : Fin 2 →₀ ℕ) :
    let J := orderedSpectrumFibreIdeal μ ι p
    Ideal.Quotient.mk J (multisymmetricPowerSum (ι := ι) R d).val =
      algebraMap R (MvPolynomial (ι × Fin 2) R ⧸ J)
        (ChartBasis.ev (chartHomEquiv μ p).2 (monomial d 1)).trace := by
  let J := orderedSpectrumFibreIdeal μ ι p
  let z := orderedChartCoordinates μ ι
  let P := orderedChartPoints μ ι
  let w := chartHomEquiv μ p
  let F := MvPolynomial.map (σ := ι × Fin 2) p.toRingHom
  let C₀ : R →+* MvPolynomial (ι × Fin 2) R := C
  have hz : (⟨F ∘ z.1, z.2.map F⟩ : {u : ChartVar μ → MvPolynomial (ι × Fin 2) R //
      IsChartPoint μ u}) = ⟨C₀ ∘ w.1, w.2.map C₀⟩ := by
    apply Subtype.ext
    funext v
    exact MvPolynomial.map_C p.toRingHom (Ideal.Quotient.mk (chartIdeal μ) (X v))
  have ht : F (ChartBasis.ev z.2 (monomial d 1)).trace =
      C₀ (ChartBasis.ev w.2 (monomial d 1)).trace := by
    rw [AddMonoidHom.map_trace F, AddMonoidHom.map_trace C₀]
    change (F.mapMatrix _).trace = (C₀.mapMatrix _).trace
    rw [ChartBasis.map_ev z.2 F, ChartBasis.map_ev w.2 C₀]
    simp only [MvPolynomial.map_monomial, map_one]
    let T (u : {u : ChartVar μ → MvPolynomial (ι × Fin 2) R // IsChartPoint μ u}) :=
      (ChartBasis.ev u.2 (monomial d 1)).trace
    change T ⟨F ∘ z.1, z.2.map F⟩ = T ⟨C₀ ∘ w.1, w.2.map C₀⟩
    rw [hz]
  have hP (i : ι) : F (eval (P i) (monomial d 1)) = labelledMonomial R i d := by
    rw [map_eval F (P i), MvPolynomial.map_monomial, map_one, labelledMonomial, rename_eq_aeval]
    have he : F ∘ P i = X ∘ Prod.mk i := funext fun j => MvPolynomial.map_X p.toRingHom (i, j)
    simp only [he, MvPolynomial.eval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul]
  have hm : (ChartBasis.ev z.2 (monomial d 1)).trace - ∑ i, eval (P i) (monomial d 1) ∈
      (traceIdeal z.2 P).radical := Ideal.le_radical (Ideal.subset_span ⟨d, rfl⟩)
  have hJ : J = (traceIdeal z.2 P).radical.map F :=
    map_orderedSpectrumChart_radical_eq_map_traceIdeal_radical F
  have he : F ((ChartBasis.ev z.2 (monomial d 1)).trace - ∑ i, eval (P i) (monomial d 1)) ∈ J :=
    hJ.symm ▸ Ideal.mem_map_of_mem F hm
  rw [map_sub, map_sum, ht] at he
  simp only [hP] at he
  exact (Ideal.Quotient.eq.mpr he).symm

section FamilyRelabel

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- An equivalence of labels induces an algebra equivalence of ordered families over their affine base. -/
def orderedSpectrumFibreRelabel {κ : Type*} [Fintype κ] (e : ι ≃ κ)
    (p : ChartRing μ →ₐ[ℂ] R) :
    (MvPolynomial (ι × Fin 2) R ⧸ orderedSpectrumFibreIdeal μ ι p) ≃ₐ[R]
      (MvPolynomial (κ × Fin 2) R ⧸ orderedSpectrumFibreIdeal μ κ p) :=
  Ideal.quotientEquivAlg _ _ (renameEquiv R (e.prodCongr (Equiv.refl (Fin 2))))
    (map_rename_orderedSpectrumFibreIdeal e p).symm

/-- Relabeling a function on the ordered fibre renames its polynomial representative and leaves the
two plane directions fixed. -/
theorem orderedSpectrumFibreRelabel_mk {κ : Type*} [Fintype κ] (e : ι ≃ κ)
    (p : ChartRing μ →ₐ[ℂ] R) (f : MvPolynomial (ι × Fin 2) R) :
    orderedSpectrumFibreRelabel e p (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (rename (Prod.map e id) f) := rfl

end FamilyRelabel

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- On every affine complex base, a function on the ordered family fixed by
label permutations comes from the base ring. Unnormalized orbit sums lie in
the algebra generated by the multisymmetric power sums, and these specialize
to multiplication traces. Division by the group order takes place in ℂ and
therefore also works when the base ring has nilpotents. -/
theorem orderedSpectrumFibre_eq_scalar_of_fixed (p : ChartRing μ →ₐ[ℂ] R)
    (b : MvPolynomial (ι × Fin 2) R ⧸ orderedSpectrumFibreIdeal μ ι p)
    (hb : ∀ g : Equiv.Perm ι, orderedSpectrumFibreRelabel g p b = b) :
    ∃ c : R, algebraMap R _ c = b := by
  classical
  let q := Ideal.Quotient.mkₐ R (orderedSpectrumFibreIdeal μ ι p)
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective b
  let n := Fintype.card (Equiv.Perm ι)
  let c := algebraMap ℂ R (n : ℂ)⁻¹
  have hc : c * (n : R) = 1 := by
    rw [← map_natCast (algebraMap ℂ R), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), map_one]
  let S : Subalgebra R (MvPolynomial (ι × Fin 2) R ⧸ orderedSpectrumFibreIdeal μ ι p) := ⊥
  have hs : Algebra.adjoin R (Set.range fun d : Fin 2 →₀ ℕ => (multisymmetricPowerSum (ι := ι) R d).val) ≤ S.comap q := by
    apply Algebra.adjoin_le
    rintro _ ⟨d, rfl⟩
    exact Algebra.mem_bot.mpr ⟨_, (orderedSpectrumFibre_powerSum_eq_trace p d).symm⟩
  have hq (g : Equiv.Perm ι) : q (rename (Prod.map g id) f) = b := by
    change Ideal.Quotient.mk _ (rename (Prod.map g id) f) = _
    rw [← orderedSpectrumFibreRelabel_mk g p f, hf, hb]
  have hsum : q (∑ g : Equiv.Perm ι, rename (Prod.map g id) f) ∈ S := hs (sum_rename_mem_adjoin f)
  have h := S.smul_mem hsum c
  simp only [map_sum, hq, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul] at h
  rw [show c * (Fintype.card (Equiv.Perm ι) : R) = 1 from hc, one_smul] at h
  exact Algebra.mem_bot.mp h

/-- The coordinate ring of the scheme-theoretic ordered fibre over the given affine chart family. -/
private abbrev FibreRing (ι : Type*) [Fintype ι] (p : ChartRing μ →ₐ[ℂ] R) :=
  MvPolynomial (ι × Fin 2) R ⧸ orderedSpectrumFibreIdeal μ ι p

/-- Averages a fibre element over permutations of its labels, using the normalized Reynolds
operator. -/
private def average (p : ChartRing μ →ₐ[ℂ] R) : FibreRing ι p →ₗ[R] FibreRing ι p := by
  classical
  exact algebraMap ℂ R (Fintype.card (Equiv.Perm ι) : ℂ)⁻¹ •
    ∑ g : Equiv.Perm ι, (orderedSpectrumFibreRelabel g p).toLinearMap

/-- Every relabelling fixes the average of a fibre element. -/
private theorem relabel_average (p : ChartRing μ →ₐ[ℂ] R)
    (g : Equiv.Perm ι) (x : FibreRing ι p) :
    orderedSpectrumFibreRelabel g p (average p x) = average p x := by
  classical
  have hmul (h : Equiv.Perm ι) :
      orderedSpectrumFibreRelabel g p (orderedSpectrumFibreRelabel h p x) =
        orderedSpectrumFibreRelabel (g * h) p x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [orderedSpectrumFibreRelabel_mk, rename_rename]
    rfl
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, AlgEquiv.toLinearMap_apply,
    map_smul, map_sum, hmul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun h : Equiv.Perm ι => orderedSpectrumFibreRelabel h p x)

/-- The permutation average in a relative ordered algebra belongs to the image of the scalars. -/
private theorem average_eq_scalar (p : ChartRing μ →ₐ[ℂ] R) (x : FibreRing ι p) :
    ∃ c : R, algebraMap R (FibreRing ι p) c = average p x :=
  orderedSpectrumFibre_eq_scalar_of_fixed p _ fun g => relabel_average p g x

open Classical in
/-- On each affine fibre, the normalized Reynolds sum of any element is a
scalar from the base. For a plane-torus trace at a monomial fibre this
identifies the range of the averaging operator with the constants. -/
theorem orderedSpectrumFibre_average_eq_scalar (p : ChartRing μ →ₐ[ℂ] R)
    (x : MvPolynomial (ι × Fin 2) R ⧸ orderedSpectrumFibreIdeal μ ι p) :
    ∃ c : R, algebraMap R _ c = algebraMap ℂ R (Fintype.card (Equiv.Perm ι) : ℂ)⁻¹ •
      ∑ g : Equiv.Perm ι, orderedSpectrumFibreRelabel g p x := by
  classical
  obtain ⟨c, hc⟩ := average_eq_scalar p x
  refine ⟨c, hc.trans ?_⟩
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply]
  rfl

set_option maxSynthPendingDepth 4 in
/-- A function on the tensor product of the two ordered algebras fixed by
independent label permutations comes from the common affine base. The proof
applies the two Reynolds projections to pure tensors and extends by additivity. -/
theorem orderedSpectrumFibreTensor_eq_scalar_of_fixed {ν : YoungDiagram} {κ : Type*} [Fintype κ]
    (p : ChartRing μ →ₐ[ℂ] R) (q : ChartRing ν →ₐ[ℂ] R)
    (x : (MvPolynomial (ι × Fin 2) R ⧸ orderedSpectrumFibreIdeal μ ι p) ⊗[R]
      (MvPolynomial (κ × Fin 2) R ⧸ orderedSpectrumFibreIdeal ν κ q))
    (hx : ∀ (g : Equiv.Perm ι) (h : Equiv.Perm κ),
      TensorProduct.map (orderedSpectrumFibreRelabel g p).toLinearMap
        (orderedSpectrumFibreRelabel h q).toLinearMap x = x) :
    ∃ c : R, algebraMap R (FibreRing ι p ⊗[R] FibreRing κ q) c = x := by
  classical
  let L := FibreRing ι p
  let M := FibreRing κ q
  let D : (L ⊗[R] M) →ₗ[R] (L ⊗[R] M) := TensorProduct.map (average p) (average q)
  let n := Fintype.card (Equiv.Perm ι)
  let m := Fintype.card (Equiv.Perm κ)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hD : D = (algebraMap ℂ R (n : ℂ)⁻¹ * algebraMap ℂ R (m : ℂ)⁻¹) •
      ∑ g : Equiv.Perm ι, ∑ h : Equiv.Perm κ,
        TensorProduct.map (orderedSpectrumFibreRelabel g p).toLinearMap
          (orderedSpectrumFibreRelabel h q).toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    simp only [D, average, TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.sum_apply,
      TensorProduct.smul_tmul_smul, TensorProduct.sum_tmul, TensorProduct.tmul_sum, n, m]
    congr 1
    exact Finset.sum_comm
  have hDx : D x = x := by
    have hsc : (algebraMap ℂ R (n : ℂ)⁻¹ * algebraMap ℂ R (m : ℂ)⁻¹) * ((n : R) * (m : R)) = 1 := by
      rw [← map_natCast (algebraMap ℂ R) n, ← map_natCast (algebraMap ℂ R) m, ← map_mul, ← map_mul, ← map_mul, show ((n : ℂ)⁻¹ * (m : ℂ)⁻¹) * (n * m) = 1 by field_simp, map_one]
    dsimp only [n, m] at hsc
    simpa only [LinearMap.smul_apply, LinearMap.sum_apply, hx, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul, n, m, hsc, one_smul] using
      LinearMap.congr_fun hD x
  let S : Subalgebra R (L ⊗[R] M) := ⊥
  have hs : ∀ t : L ⊗[R] M, D t ∈ S := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using S.zero_mem
    | tmul a b =>
      obtain ⟨c, hc⟩ := average_eq_scalar p a
      obtain ⟨d, hd⟩ := average_eq_scalar q b
      refine Algebra.mem_bot.mpr ⟨c * d, ?_⟩
      change algebraMap R (L ⊗[R] M) _ = TensorProduct.map (average p) (average q) (a ⊗ₜ[R] b)
      rw [TensorProduct.map_tmul, ← hc, ← hd]
      simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul_smul,
        Algebra.TensorProduct.one_def]
    | add a b ha hb =>
      rw [map_add]
      exact S.add_mem ha hb
  exact Algebra.mem_bot.mp (hDx ▸ hs x)

end
end UnionCorr.Isospectral
