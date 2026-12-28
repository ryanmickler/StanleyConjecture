import StanleyConj.GenKTTTori

/-!
# Restricting two plane scalings to a space of generators

In §6 of `notes/geometric_ktt/horn_separation.md` the scalings act on the coordinate ring of a
cone and preserve its space of linear forms. This file restricts such actions to an invariant
subspace. If joint weight vectors span the subspace, the restricted operators form a plane action
in the sense of `GenKTTTori`. The spanning vectors may satisfy linear relations.
-/

namespace UnionCorr.KTT.Tori

variable {R : Type} [CommRing R] [Algebra ℂ R] {ι : Type}

/-- A linear equivalence maps a span onto itself when it multiplies
each generator by a unit. The reverse inclusion uses invertibility of
each scalar and does not require a linearly independent family. -/
private theorem map_span_eigen (W : Submodule ℂ R) (x : ι → R)
    (hx : Submodule.span ℂ (Set.range x) = W) (e : R ≃ₗ[ℂ] R)
    (he : ∀ i, ∃ a : ℂˣ, e (x i) = (a : ℂ) • x i) :
    W.map e.toLinearMap = W := by
  rw [← hx, Submodule.map_span, ← Set.range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := he i
    change e (x i) ∈ Submodule.span ℂ (Set.range x)
    rw [ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := he i
    apply (Submodule.smul_mem_iff_of_isUnit _ a.isUnit).mp
    rw [← ha]
    exact Submodule.subset_span ⟨i, rfl⟩

/-- Let `H` and `A` be families of algebra automorphisms of `R`, and let joint weight vectors
`x i` with integral weights span a subspace `W`. Then `H` and `A` restrict to a plane action on
`W`. The restricted maps agree with the given automorphisms on all of `W`. -/
theorem restrict_plane (W : Submodule ℂ R) (H A : ℂˣ → R ≃ₐ[ℂ] R) (x : ι → R)
    (hx : Submodule.span ℂ (Set.range x) = W)
    (hx' : ∀ i, ∃ k l : ℤ, (∀ c : ℂˣ, H c (x i) = (↑(c ^ k) : ℂ) • x i) ∧
      (∀ c : ℂˣ, A c (x i) = (↑(c ^ l) : ℂ) • x i)) :
    ∃ H' A' : ℂˣ → W ≃ₗ[ℂ] W, Plane H' A' ∧
      (∀ c (y : W), (H' c y).val = H c y.val) ∧
      (∀ c (y : W), (A' c y).val = A c y.val) := by
  choose k l hk hl using hx'
  let H' := fun c : ℂˣ => (H c).toLinearEquiv.ofSubmodules W W
    (map_span_eigen W x hx (H c).toLinearEquiv (fun i => ⟨c ^ k i, hk i c⟩))
  let A' := fun c : ℂˣ => (A c).toLinearEquiv.ofSubmodules W W
    (map_span_eigen W x hx (A c).toLinearEquiv (fun i => ⟨c ^ l i, hl i c⟩))
  refine ⟨H', A', ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  have hmem : ∀ i, x i ∈ W := fun i => hx.le (Submodule.subset_span ⟨i, rfl⟩)
  have hspan := (W.span_range_subtype_eq_top_iff hmem).mpr hx
  refine top_unique (hspan.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  exact ⟨k i, l i, fun c => Subtype.ext (hk i c), fun c => Subtype.ext (hl i c)⟩

end UnionCorr.KTT.Tori
