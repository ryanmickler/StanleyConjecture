import StanleyConj.HookRibbonNodalReduced
import StanleyConj.WGAOpen
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Density of the cyclic locus after étale pullback

Codex, *The union germ and both limit dimensions for an arbitrary hook*,
`bdd_hook_germ.md` at `52e4bc7`, §3, proof of (9). For the graph
direction we use the cyclic open of `UnionCorr.WGA.aOpen` instead of the
distinct point locus. Its defining nonzerodivisor from
`UnionCorr.WGA.aOpenAvoid` remains regular after flat base change. This
permits a polynomial test on that locus for membership in the scheme
ideal locally at the parameter origin.
-/

noncomputable section

namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.Window UnionCorr.WGA MvPolynomial

/-- Flat base change preserves cancellation by an element modulo an ideal. -/
theorem flat_cancel {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] (I : Ideal A) (c : A)
    (hc : ∀ f, c * f ∈ I → f ∈ I) (g : B)
    (hg : algebraMap A B c * g ∈ I.map (algebraMap A B)) :
    g ∈ I.map (algebraMap A B) := by
  have hr : IsSMulRegular (A ⧸ I) c :=
    (isSMulRegular_quotient_iff_mem_of_smul_mem I c).mpr hc
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
  have h := hr.of_flat_of_isBaseChange (TensorProduct.isBaseChange A (A ⧸ I) B)
  have he := (e.toLinearEquiv.isSMulRegular_congr (algebraMap A B c)).mpr h
  exact mem_of_isSMulRegular_quotient_of_smul_mem he hg

/-- A nonzerodivisor modulo the larger ideal is still regular after
first dividing by any smaller ideal and extending by a flat map. -/
theorem flat_cancel_quot {R B : Type} [CommRing R] [CommRing B]
    {J I : Ideal R} (hJI : J ≤ I) [Algebra (R ⧸ J) B] [Module.Flat (R ⧸ J) B]
    (c : R) (hc : ∀ f, c * f ∈ I → f ∈ I) :
    let φ := (algebraMap (R ⧸ J) B).comp (Ideal.Quotient.mk J)
    ∀ g, φ c * g ∈ I.map φ → g ∈ I.map φ := by
  let q := Ideal.Quotient.mk J
  have hr : ∀ f, q c * f ∈ I.map q → f ∈ I.map q := by
    intro f hf
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective f
    rw [← _root_.map_mul] at hf
    have hmem : c * r ∈ (I.map q).comap q := hf
    rw [Ideal.comap_map_mk hJI] at hmem
    exact Ideal.mem_map_of_mem q (hc r hmem)
  intro φ g hg
  unfold φ at hg ⊢
  rw [← Ideal.map_map] at hg ⊢
  exact flat_cancel (I.map q) (q c) hr g hg

variable {σ τ : Type} (N : σ → Pol τ) (d : Pol τ)

/-- A point of the principal open evaluated on the numerator fractions. -/
def fracPoint (y : τ → ℂ) : σ → ℂ := fun i => (eval y d)⁻¹ * eval y (N i)

/-- Specializing fractions at a point with nonzero denominator is the
same as evaluating the original polynomial on the point of the chart. -/
theorem eval_fractions (y : τ → ℂ) (hy : eval y d ≠ 0) (f : Pol σ) :
    IsLocalization.Away.lift d (g := eval y) (isUnit_iff_ne_zero.mpr hy)
      (fractions N d f) = eval (fracPoint N d y) f := by
  let ρ := IsLocalization.Away.lift d (g := eval y) (isUnit_iff_ne_zero.mpr hy)
    (S := Localization.Away d)
  have hρ (g : Pol τ) : ρ (algebraMap _ (Localization.Away d) g) = eval y g :=
    IsLocalization.Away.lift_eq _ _ _
  have he : ρ.comp (fractions N d).toRingHom = eval (fracPoint N d y) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ρ (fractions N d (C c)) = _
      rw [fractions, aeval_C]
      rw [IsScalarTower.algebraMap_apply ℂ (Pol τ) (Localization.Away d), hρ, eval_C]
      exact eval_C _
    · intro i
      have h := congrArg ρ (fractions_X N d i)
      rw [_root_.map_mul, hρ, hρ] at h
      rw [eval_X]
      change ρ (fractions N d (X i)) = (eval y d)⁻¹ * eval y (N i)
      rw [← h, inv_mul_cancel_left₀ hy]
  exact RingHom.congr_fun he f

/-- On the principal open a point of the polynomial contraction is
exactly a point whose chart fractions satisfy the original equations. -/
theorem pullIdeal_point (I : Ideal (Pol σ)) (y : τ → ℂ) (hy : eval y d ≠ 0) :
    y ∈ zeroLocus ℂ (pullIdeal N d I) ↔ fracPoint N d y ∈ zeroLocus ℂ I := by
  let S := Localization.Away d
  let i := algebraMap (Pol τ) S
  let ρ : S →+* ℂ := IsLocalization.Away.lift d (g := eval y) (isUnit_iff_ne_zero.mpr hy)
  have he (g : Pol τ) : ρ (i g) = eval y g := IsLocalization.Away.lift_eq _ _ _
  have he' (f : Pol σ) : ρ (fractions N d f) = eval (fracPoint N d y) f :=
    eval_fractions N d y hy f
  have hm : (pullIdeal N d I).map i = I.map (fractions N d) :=
    IsLocalization.map_under (Submonoid.powers d) S _
  rw [mem_zeroLocus_iff, mem_zeroLocus_iff]
  constructor
  · intro h f hf
    have hl : I.map (fractions N d) ≤ RingHom.ker ρ := by
      rw [← hm, Ideal.map_le_iff_le_comap]
      intro g hg
      change ρ (i g) = 0
      rw [he]
      exact h g hg
    rw [aeval_eq_eval, ← he']
    exact hl (Ideal.mem_map_of_mem _ hf)
  · intro h g hg
    have hl : I.map (fractions N d) ≤ RingHom.ker ρ := by
      rw [Ideal.map_le_iff_le_comap]
      intro f hf
      change ρ (fractions N d f) = 0
      rw [he']
      exact h f hf
    rw [aeval_eq_eval, ← he]
    exact hl hg

/-- Clear the second localization by a polynomial unit at the origin. -/
theorem clear_open (hd : constantCoeff d = 1) (K : Ideal (Localization.Away d))
    (t : Localization.Away d) (ht : originEval d hd t ≠ 0) (f : Pol τ)
    (hf : algebraMap _ (Localization.Away t) (algebraMap _ (Localization.Away d) f) ∈
      K.map (algebraMap _ (Localization.Away t))) :
    ∃ u, constantCoeff u ≠ 0 ∧ u * f ∈ K.under (Pol τ) := by
  let S := Localization.Away d
  let T := Localization.Away t
  let ι := algebraMap (Pol τ) S
  obtain ⟨m,⟨n,rfl⟩,hmem⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers t) T K (ι f)).mp hf
  obtain ⟨⟨u,y⟩,hu⟩ := IsLocalization.surj (Submonoid.powers d) (t^n)
  change t^n * ι y.val = ι u at hu
  refine ⟨u,?_,?_⟩
  · have hv (x : Pol τ) : originEval d hd (ι x) = constantCoeff x := by
      rw [originEval, show ι = algebraMap (Pol τ) (Localization.Away d) from rfl,
        IsLocalization.Away.lift_eq, eval_zero]
    have hy : constantCoeff y.val = 1 := by
      obtain ⟨k,hk⟩ := y.property
      rw [← hk, map_pow, hd, one_pow]
    rw [← hv, ← hu, _root_.map_mul, hv, hy, mul_one, map_pow]
    exact pow_ne_zero n ht
  · change ι (u * f) ∈ K
    rw [_root_.map_mul, ← hu, mul_comm (t^n), mul_assoc]
    exact K.mul_mem_left _ hmem

/-- A polynomial vanishing on the inverse image of `c ≠ 0` belongs
to the extended ideal on the étale open, provided multiplication by
`c` is injective modulo the original radical ideal. -/
theorem etale_test [Fintype σ] [Fintype τ] {J I : Ideal (Pol σ)}
    (hJI : J ≤ I) (hI : I.IsRadical) (hJ : ∀ g ∈ J, fractions N d g = 0)
    (t : Localization.Away d)
    (he : letI := (chartPull J N d hJ).toRingHom.toAlgebra
          Algebra.Etale (Pol σ ⧸ J) (Localization.Away t))
    (c : Pol σ) (hc : ∀ g, c * g ∈ I → g ∈ I) (f : Pol τ)
    (hf : ∀ y, eval y d ≠ 0 → fracPoint N d y ∈ zeroLocus ℂ I →
      eval (fracPoint N d y) c ≠ 0 → eval y f = 0) :
    algebraMap _ (Localization.Away t) (algebraMap _ (Localization.Away d) f) ∈
      (I.map (fractions N d)).map (algebraMap _ (Localization.Away t)) := by
  let S := Localization.Away d
  let T := Localization.Away t
  let i := algebraMap (Pol τ) S
  let j := algebraMap S T
  let K := I.map (fractions N d)
  let L := K.map j
  obtain ⟨⟨p,s⟩,hp⟩ := IsLocalization.surj (Submonoid.powers d) (fractions N d c)
  change fractions N d c * i s.val = i p at hp
  have hr : d * (p * f) ∈ (pullIdeal N d I).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro y hy
    rw [aeval_eq_eval, _root_.map_mul, _root_.map_mul]
    by_cases hd : eval y d = 0
    · rw [hd, zero_mul]
    by_cases hcy : eval (fracPoint N d y) c = 0
    · let ρ : S →+* ℂ := IsLocalization.Away.lift d (g := eval y) (isUnit_iff_ne_zero.mpr hd)
      have hρ (g : Pol τ) : ρ (i g) = eval y g := IsLocalization.Away.lift_eq _ _ _
      have hcp := congrArg ρ hp
      rw [_root_.map_mul, hρ, hρ, show ρ (fractions N d c) = _ from eval_fractions N d y hd c,
        hcy, zero_mul] at hcp
      rw [← hcp, zero_mul, mul_zero]
    rw [hf y hd ((pullIdeal_point N d I y hd).mp hy) hcy, mul_zero, mul_zero]
  have hL : L.IsRadical := etale_pullback_radical hJI hI N d hJ t he
  have hm : j (i (d * (p * f))) ∈ L := by
    obtain ⟨n,hn⟩ := hr
    apply (Ideal.radical_eq_iff.mpr hL).le
    refine ⟨n,?_⟩
    rw [← map_pow, ← map_pow]
    exact Ideal.mem_map_of_mem j (show i _ ∈ K from hn)
  have hd : IsUnit (j (i d)) := (IsLocalization.Away.algebraMap_isUnit d (S := S)).map j
  have hs : IsUnit (j (i s.val)) := (IsLocalization.map_units S s).map j
  rw [_root_.map_mul, _root_.map_mul, L.unit_mul_mem_iff_mem hd,
    _root_.map_mul, ← hp, _root_.map_mul, _root_.map_mul] at hm
  rw [mul_comm _ (j (i s.val)), mul_assoc, L.unit_mul_mem_iff_mem hs] at hm
  let := (chartPull J N d hJ).toRingHom.toAlgebra
  have : Algebra.Etale (Pol σ ⧸ J) T := he
  let φ := (algebraMap (Pol σ ⧸ J) T).comp (Ideal.Quotient.mk J)
  have hφ : φ = j.comp (fractions N d).toRingHom := by
    unfold φ
    rw [IsScalarTower.algebraMap_eq (Pol σ ⧸ J) S T]
    rfl
  have hreg := flat_cancel_quot (B := T) hJI c hc
  change ∀ g, φ c * g ∈ I.map φ → g ∈ I.map φ at hreg
  rw [hφ, ← Ideal.map_map] at hreg
  exact hreg _ hm

/-- Near the skew point it suffices to test a polynomial on the
actual cyclic graph with the orbit denominator nonzero. The multiplier
clears the shrinking of the étale chart and is a unit at the origin.
There is no rank assumption on the two skew shifts. -/
theorem graphIdeal_of_cyclic {ν lam : YoungDiagram} {a b : ℕ}
    (e : Cell (hookShape a b) ≃ Skew ν lam) (f : Pol (GraphIdx ν lam a b))
    (hf : ∀ y, eval y (blockDen (PairIdx ν lam) a b) ≠ 0 →
      fracPoint (blockNum (PairIdx ν lam) a b) (blockDen (PairIdx ν lam) a b) y ∈
        Aset ν (hookShape a b) lam → eval y f = 0) :
    ∃ u, constantCoeff u ≠ 0 ∧ u * f ∈ graphIdeal ν lam a b := by
  obtain ⟨c, _, _, hc, hpt⟩ := aOpenAvoid ν (hookShape a b) lam e
  obtain ⟨t,ht,he⟩ := blockMap_etale_open a b (PairIdx ν lam)
  apply clear_open _ (blockDen_zero _ a b) _ t ht
  apply etale_test _ _ (chart_le_graph ν lam _) (Aideal_radical ν lam _)
    (blockNum_chart _ a b) t he c hc
  intro y hd hy hne
  exact hf y hd ((aOpen ν _ lam e _ hy).mpr (hpt _ hne))

end SymFun.HookRibbon.Nodal
