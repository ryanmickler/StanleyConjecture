import StanleyConj.HookRibbonNodalOpen
import StanleyConj.WGAStage0

/-!
# Reducedness near the hook point and comparison with the reduced graph

The first density argument of Codex, `bdd_hook_germ.md` at `52e4bc7`, §3
uses reducedness on the étale open. Here we prove that reducedness and
its consequence for the tangent cone. Taking the radical of the
pulled-back ideal *before* forming the cone makes no difference at the
origin. This does not assert that the cone itself is reduced.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.Window UnionCorr.WGA UnionCorr.Isospectral MvPolynomial

variable {σ τ : Type}

/-- Extending a radical ideal containing the chart equations to the
étale open preserves radicality. The chart ring is a quotient, so we
first descend the ideal through that quotient. -/
theorem etale_pullback_radical [Fintype σ] {J I : Ideal (Pol σ)}
    (hJI : J ≤ I) (hI : I.IsRadical) (N : σ → Pol τ) (d : Pol τ)
    (hJ : ∀ g ∈ J, fractions N d g = 0) (t : Localization.Away d)
    (he : letI := (chartPull J N d hJ).toRingHom.toAlgebra
          Algebra.Etale (Pol σ ⧸ J) (Localization.Away t)) :
    ((I.map (fractions N d)).map (algebraMap _ (Localization.Away t))).IsRadical := by
  let := (chartPull J N d hJ).toRingHom.toAlgebra
  let A := Pol σ ⧸ J
  let q := Ideal.Quotient.mk J
  let S := Localization.Away d
  let T := Localization.Away t
  have : Algebra.Etale A T := he
  have hk : RingHom.ker q ≤ I := fun _ hg => hJI (Ideal.Quotient.eq_zero_iff_mem.mp hg)
  have hr := Ideal.map_radical_of_surjective (f := q) Ideal.Quotient.mk_surjective hk
  rw [Ideal.radical_eq_iff.mpr hI] at hr
  have hm := map_radical_eq_of_etale (S := T) (I.map q)
  rw [← hr] at hm
  have eq : I.map (fractions N d) = (I.map q).map (algebraMap A S) := by
    rw [Ideal.map_map]
    rfl
  rw [eq, Ideal.map_map, ← IsScalarTower.algebraMap_eq A S T]
  exact Ideal.radical_eq_iff.mp hm.symm

/-- A radical ideal on an open neighbourhood of the parameter origin
gives the same local equations as the radical of the polynomial contraction.
We clear the extra denominator by a polynomial nonzero at zero. -/
theorem under_radical_local (d : Pol τ) (hd : constantCoeff d = 1)
    (K : Ideal (Localization.Away d)) (t : Localization.Away d)
    (ht : originEval d hd t ≠ 0)
    (hK : (K.map (algebraMap _ (Localization.Away t))).IsRadical)
    (f : Pol τ) (hf : f ∈ (K.under (Pol τ)).radical) :
    ∃ u : Pol τ, constantCoeff u ≠ 0 ∧ u * f ∈ K.under (Pol τ) := by
  let S := Localization.Away d
  let T := Localization.Away t
  let ι := algebraMap (Pol τ) S
  let ρ := algebraMap S T
  have hm : ρ (ι f) ∈ K.map ρ := by
    obtain ⟨n,hn⟩ := hf
    apply (Ideal.radical_eq_iff.mpr hK).le
    refine ⟨n,?_⟩
    rw [← map_pow, ← map_pow]
    exact Ideal.mem_map_of_mem ρ hn
  obtain ⟨m,⟨n,rfl⟩,hmem⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers t) T K (ι f)).mp hm
  obtain ⟨⟨u,y⟩,hu⟩ := IsLocalization.surj (Submonoid.powers d) (t^n)
  change t^n * ι y.val = ι u at hu
  refine ⟨u,?_,?_⟩
  · have hv (x : Pol τ) : originEval d hd (ι x) = constantCoeff x := by
      rw [originEval, show ι = algebraMap (Pol τ) (Localization.Away d) from rfl,
        IsLocalization.Away.lift_eq, eval_zero]
    have hy : constantCoeff y.val = 1 := by
      obtain ⟨k,hk⟩ := y.property
      rw [← hk, map_pow, hd, one_pow]
    rw [← hv, ← hu, map_mul, hv, hy, mul_one, map_pow]
    exact pow_ne_zero n ht
  · change ι (u * f) ∈ K
    rw [map_mul, ← hu, mul_comm (t^n), mul_assoc]
    exact K.mul_mem_left _ hmem

variable (ν lam : YoungDiagram) (a b : ℕ)

/-- The graph ideal is a vanishing ideal on complex points. -/
theorem Aideal_radical (μ : YoungDiagram) : (Aideal ν μ lam).IsRadical := by
  rw [← Ideal.radical_eq_iff]
  refine le_antisymm ?_ Ideal.le_radical
  rintro f ⟨n,hn⟩
  rw [Aideal, mem_vanishingIdeal_iff] at hn ⊢
  intro z hz
  have h := hn z hz
  rw [map_pow] at h
  exact eq_zero_of_pow_eq_zero h

/-- On a principal neighbourhood of the origin, the scheme-theoretic
pullback of the annihilator graph is reduced for every skew rank. -/
theorem graph_reduced_open :
    let α := PairIdx ν lam
    let d := blockDen α a b
    let K := (Aideal ν (hookShape a b) lam).map (fractions (blockNum α a b) d)
    ∃ t : Localization.Away d, originEval d (blockDen_zero α a b) t ≠ 0 ∧
      (K.map (algebraMap _ (Localization.Away t))).IsRadical := by
  obtain ⟨t,ht,he⟩ := blockMap_etale_open a b (PairIdx ν lam)
  exact ⟨t, ht, etale_pullback_radical (chart_le_graph ν lam _)
    (Aideal_radical ν lam _) _ _ (blockNum_chart _ a b) t he⟩

/-- The polynomial graph ideal and its radical agree after localization
at the origin. The multiplier may depend on the equation. -/
theorem graphIdeal_local_radical (f : Pol (GraphIdx ν lam a b))
    (hf : f ∈ (graphIdeal ν lam a b).radical) :
    ∃ u, constantCoeff u ≠ 0 ∧ u * f ∈ graphIdeal ν lam a b := by
  obtain ⟨t,ht,hK⟩ := graph_reduced_open ν lam a b
  exact under_radical_local _ (blockDen_zero _ a b) _ t ht hK f hf

/-- The reduced and scheme-theoretic inverse images give the same
tangent cone ideal at the monomial point. -/
theorem graphIdeal_cone_radical :
    tangentConeIdeal (graphIdeal ν lam a b).radical = tangentConeIdeal (graphIdeal ν lam a b) :=
  le_antisymm (tangentConeIdeal_le_of_local _ _ (graphIdeal_local_radical ν lam a b))
    (Ideal.span_mono (Set.image_mono Ideal.le_radical))

end SymFun.HookRibbon.Nodal
