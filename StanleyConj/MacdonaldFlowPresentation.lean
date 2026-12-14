import StanleyConj.MacdonaldFlowGeneratorMultiplicity

/-!
# The homogeneous presentation of the union cone

The equality of characters in (6) of
`879bab1:notes/macdonald_flow_tangent_cone.md` determines the
size and weights of the ambient space. Choose an ordering of its
coordinates, then use the degree-one bound to construct a homogeneous
ideal and an equivariant isomorphism on the quotient rings.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


open Windowing

variable {μ ν lam : YoungDiagram}

/-- Each cell contributes two tangent directions. -/
theorem tangent_card (μ : YoungDiagram) : (tangentWts μ).card = 2 * μ.size := by
  simp [tangentWts, YoungDiagram.size, two_mul]

/-- Given the exact ambient weight equation and matching sizes, the
prescribed multiset has cardinality 2|λ| + |μ| + n²s, where n counts
the growing columns and s is the second column length of μ. The two
twists of End(W) have equal cardinality. Each diagram cell contributes
two tangent weights and the mixed list has |λ| + |ν| entries. -/
theorem ambient_card (h : ambientWeights μ ν lam + mixedWeights ν lam +
    endWeights ν lam (wt2 1 0) = vtWts μ ν lam + directWeights ν lam (μ.colLen 1) +
      endWeights ν lam (wt2 1 1)) (hs : μ.size + ν.size = lam.size) :
    (ambientWeights μ ν lam).card = ambientDim μ ν lam := by
  have he := congrArg Multiset.card h
  simp only [Multiset.card_add, mixedWeights, endWeights, vtWts, tangent_card,
    directWeights, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at he
  rw [ambientDim, sq, mul_assoc]
  unfold YoungDiagram.size at *
  omega

/-- Before adjoining ordinary degree, the ambient weights lie in
the plane torus. -/
theorem ambient_plane {d : Weight} (hd : d ∈ ambientWeights μ ν lam) : d .deg = 0 := by
  unfold ambientWeights at hd
  have h := Multiset.subset_of_le (Multiset.sub_le_self _ _)
    (Multiset.subset_of_le (Multiset.sub_le_self _ _) hd)
  simp only [vtWts, Multiset.mem_add] at h
  rcases h with (((hm|hn)|hl)|ha)|hb
  · exact tangentWts_deg μ _ hm
  · exact tangentWts_deg ν _ hn
  · exact tangentWts_deg lam _ hl
  · obtain ⟨p,_,rfl⟩ := Multiset.mem_map.mp ha
    exact wt2_deg _ _
  · obtain ⟨p,_,rfl⟩ := Multiset.mem_map.mp hb
    simp [cellWt, wt2_deg]

/-- Index an arbitrary weight multiset by its cardinality. -/
theorem enumerate (D : Multiset Weight) {n : ℕ} (h : D.card = n) :
    ∃ v : Fin n → Weight, univ.val.map v = D := by
  have hl : D.toList.length = n := by simpa using h
  rw [← hl]
  refine ⟨D.toList.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

/-- A nonempty input contains the origin of the cell diagram. -/
theorem origin_mem {ρ : YoungDiagram} (h : 0 < ρ.size) : (0,0) ∈ ρ.cells := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < ρ.cells.card from h)
  exact ρ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) ha

end MacdonaldFlow.Cone.Generators

namespace MacdonaldFlow.Cone

open Generators

variable {μ ν lam : YoungDiagram}

/-- Construct a graded presentation of the scheme-theoretic union tangent
cone for two nonempty diagrams, ν ⊆ λ and |μ| + |ν| = |λ|, assuming
the monomial point is on the union. This is the embedding step of
`879bab1:notes/macdonald_flow_tangent_cone.md`, §3, (6).

`Generators.ambient_bound` supplies both exact subtraction of the
prescribed weights and a dimension bound in every plane weight.
Enumerate the multiset and choose a basis of each degree-one span.
Sending surplus coordinates to zero presents the original quotient
with its refined grading. This form uses no Schur specialization,
comparison with the pairing or hypothesis on a resolution. -/
theorem nonempty_presentation_of_onUnion (hm : 0 < μ.size) (hn : 0 < ν.size)
    (hle : ν ≤ lam) (hs : μ.size + ν.size = lam.size) (hu : OnUnion μ ν lam) :
    Nonempty (Presentation μ ν lam) := by
  obtain ⟨he, hb⟩ := ambient_bound (origin_mem hm) (origin_mem hn) hle hs hu
  obtain ⟨v, hv⟩ := enumerate _ (ambient_card he hs)
  have hp (i) : v i .deg = 0 := by
    apply ambient_plane (μ := μ) (ν := ν) (lam := lam)
    rw [← hv]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (mem_univ i), rfl⟩
  have hw : HasAmbientWeights μ ν lam v := by
    rw [HasAmbientWeights, hv]
    exact he
  obtain ⟨J, e, hJ, hf, hg⟩ := presentation_of_bound (wT_deg μ ν lam) hp
    (LinCone.tc_homogeneous μ ν lam) (fun d => by
      rw [← count_weights, weights, hv]
      exact hb d)
  exact ⟨⟨v, hp, hw, J, hJ, e, hf, hg⟩⟩

/-- On Schur support with both inputs nonempty, the scheme-theoretic cone
has a presentation in 𝒱ₛ. Support gives containment and matching sizes.
`Generators.on_union` deduces point membership from Claim K, so the
remaining construction is `nonempty_presentation_of_onUnion`.
The LR coefficient may be greater than one. No Macdonald family
is part of the data of the presentation. -/
theorem nonempty_presentation (hm : 0 < μ.size) (hn : 0 < ν.size)
    (h : Supported μ ν lam) : Nonempty (Presentation μ ν lam) :=
  nonempty_presentation_of_onUnion hm hn h.diagrams_le.2 h.size (on_union h)

end MacdonaldFlow.Cone
