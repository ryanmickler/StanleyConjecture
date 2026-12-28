import StanleyConj.GenKTTInfPoint

/-!
# Centering and products of infinitesimal families

This module proves two descriptions of infinitesimal families that `GenKTTDisjointGraph.lean`
uses for the comparison at disjoint supports in §2 of `notes/geometric_ktt/horn_separation.md`. A
family with residue zero on a translated ideal corresponds to a family on the original ideal with
a prescribed residue point (`InfPoint.transl_iff`). A family on a product of schemes is a pair of
families on the factors (`InfPoint.prodIdeal_iff`). Both hold over any commutative ℂ-algebra with
a residue map to ℂ, whose kernel need not be nilpotent.
-/

namespace UnionCorr.KTT

open MvPolynomial StairTC

variable {σ τ R : Type} [CommRing R] [Algebra ℂ R]

/-- A tuple is an infinitesimal family on the scheme defined by `I` if and only if its
coordinates have residue zero and `I` is contained in the kernel of evaluation at the tuple. -/
private theorem infPoint_iff_ker (I : Ideal (MvPolynomial σ ℂ)) (r : R →ₐ[ℂ] ℂ)
    (x : σ → R) :
    InfPoint I r x ↔ (∀ i, r (x i) = 0) ∧ I ≤ RingHom.ker (aeval x).toRingHom :=
  ⟨fun h => ⟨h.center, fun f hf => h.vanishes f hf⟩, fun h => ⟨h.1, fun _ hf => h.2 hf⟩⟩

/-- Consider the ideal of the polynomials `f(· + p)` with `f ∈ I`. A tuple `x` is an
infinitesimal family on its scheme if and only if `x + p` has residue `p` and satisfies the
equations in `I`. -/
theorem InfPoint.transl_iff (I : Ideal (MvPolynomial σ ℂ)) (p : σ → ℂ)
    (r : R →ₐ[ℂ] ℂ) (x : σ → R) :
    InfPoint (I.map (Window.transl p)) r x ↔
      r ∘ (fun i => x i + algebraMap ℂ R (p i)) = p ∧
      ∀ f ∈ I, aeval (fun i => x i + algebraMap ℂ R (p i)) f = 0 := by
  rw [infPoint_iff_ker, Ideal.map_le_iff_le_comap]
  refine and_congr ?_ ?_
  · rw [_root_.funext_iff]
    simp
  · have he : (aeval x).comp (Window.transl p) =
        aeval (fun i => x i + algebraMap ℂ R (p i)) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, transl_X', map_add, aeval_X, aeval_C, aeval_X]
    change (∀ f ∈ I, ((aeval x).comp (Window.transl p)) f = 0) ↔ _
    rw [he]

/-- A tuple is an infinitesimal family on the product of two schemes if and only if its two parts
are infinitesimal families on the factors, over the same algebra and with the same residue map. -/
theorem InfPoint.prodIdeal_iff (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ))
    (r : R →ₐ[ℂ] ℂ) (z : σ ⊕ τ → R) :
    InfPoint (prodIdeal I J) r z ↔
      InfPoint I r (z ∘ Sum.inl) ∧ InfPoint J r (z ∘ Sum.inr) := by
  have he {ι : Type} (e : ι → σ ⊕ τ) :
      Ideal.comap (rename e) (RingHom.ker (aeval (R := ℂ) z).toRingHom) =
        RingHom.ker (aeval (R := ℂ) (z ∘ e)).toRingHom := by
    ext f
    change aeval z (rename e f) = 0 ↔ aeval (z ∘ e) f = 0
    rw [aeval_rename]
  simp only [infPoint_iff_ker, prodIdeal, sup_le_iff, Ideal.map_le_iff_le_comap, he,
    Sum.forall, Function.comp_apply]
  exact and_and_and_comm

/-- If `p` is a common zero of `I`, then the ideal of the polynomials `f(· + p)` with `f ∈ I`
contains only polynomials with zero constant term. This is the hypothesis of the residue map
`CutRing.res`. -/
theorem map_transl_le_degGe_one (I : Ideal (MvPolynomial σ ℂ)) (p : σ → ℂ)
    (hp : p ∈ zeroLocus ℂ I) : I.map (Window.transl p) ≤ degGe 1 := by
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  apply mem_degGe_one
  rw [constantCoeff_transl, ← aeval_eq_eval]
  exact hp f hf

end UnionCorr.KTT
