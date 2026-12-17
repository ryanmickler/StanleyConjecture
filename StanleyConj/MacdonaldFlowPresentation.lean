import StanleyConj.MacdonaldFlowGeneratorMultiplicity

/-!
# A graded presentation of the union tangent cone in the ambient space 𝒱_s

This module constructs a graded presentation
(`MacdonaldFlow.Cone.Presentation`) of the scheme-theoretic union tangent
cone TC_T of a triple T = (μ, ν; λ) in the ambient space 𝒱_s of (6) in
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §3, with
s := μ′₂. There are two main results.

* `MacdonaldFlow.Cone.nonempty_presentation_of_onUnion`: if μ and ν are
  nonempty, ν ⊆ λ, |μ| + |ν| = |λ| and the monomial point lies on the
  union correspondence, a presentation exists. As recorded in
  `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
  "Constructing the presentation", this proof uses no admissions.
* `MacdonaldFlow.Cone.nonempty_presentation`: if μ and ν are nonempty and
  the triple has Schur support, a presentation exists. Membership of the
  monomial point in the union comes from `on_union`, which uses Claim K, so
  this result depends on the two cited theorems of Haiman,
  `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
  `UnionCorr.haiman2001_theorem_2_monomial_fibre`.

The coordinate weights of 𝒱_s enumerate the multiset difference
(V_T + D_s + βD) − qD − M (`ambientWeights`). By `ambient_bound` this
multiset satisfies the character equation and has, in every plane weight,
at least as many elements as the degree-one multiplicity of the cone;
`presentation_of_bound` then gives the homogeneous ideal and the
isomorphism. The construction uses the ideal
of lowest forms without passing to its radical, and uses no Macdonald
polynomial and no hypothesis on a resolution.

## Notation

N := |λ|, k := |μ|, n is the number of growing columns of λ/ν, and
dim 𝒱_s = 2N + k + n²s (`MacdonaldFlow.Cone.ambientDim`). V_T, D_s, M, qD
and βD are the multisets of weights of `MacdonaldFlowCone`.

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §3, (6);
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
"Constructing the presentation", item 5.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


open Windowing

variable {μ ν lam : YoungDiagram}

/-- The tangent weights of the Hilbert scheme at I_μ form a multiset with
2|μ| elements, two for each cell. -/
theorem tangent_card (μ : YoungDiagram) : (tangentWts μ).card = 2 * μ.size := by
  simp [tangentWts, YoungDiagram.size, two_mul]

/-- Let 𝒲 := (V_T + D_s + βD) − qD − M, with truncated subtraction
(`ambientWeights`). If 𝒲 + M + qD = V_T + D_s + βD and |μ| + |ν| = |λ|, then
𝒲 has 2|λ| + |μ| + n²s elements (`ambientDim`), where n is the number of
growing columns and s = μ′₂. The proof counts elements:
qD and βD have the same number, V_T has 2(|μ| + |ν| + |λ|), M has |λ| + |ν|
and D_s has n²s. -/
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

/-- Every element of the multiset difference (V_T + D_s + βD) − qD − M
(`ambientWeights`) is a plane weight, with ordinary degree component zero. -/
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

/-- A multiset D of weights with n elements is the multiset of values of some
function from {0, …, n − 1} to weights. -/
theorem enumerate (D : Multiset Weight) {n : ℕ} (h : D.card = n) :
    ∃ v : Fin n → Weight, univ.val.map v = D := by
  have hl : D.toList.length = n := by simpa using h
  rw [← hl]
  refine ⟨D.toList.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

/-- A nonempty diagram contains the cell (0, 0). -/
theorem origin_mem {ρ : YoungDiagram} (h : 0 < ρ.size) : (0,0) ∈ ρ.cells := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < ρ.cells.card from h)
  exact ρ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) ha

end MacdonaldFlow.Cone.Generators

namespace MacdonaldFlow.Cone

open Generators

variable {μ ν lam : YoungDiagram}

/-- Let μ and ν be nonempty, ν ⊆ λ and |μ| + |ν| = |λ|, and assume the monomial
point lies on the union correspondence. Then the scheme-theoretic union
tangent cone has a graded presentation in 𝒱_s
(`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §3, (6)).

`Generators.ambient_bound` shows that the multiset difference
(V_T + D_s + βD) − qD − M (`ambientWeights`) satisfies the character
equation and bounds the degree-one multiplicities. The
coordinates are an enumeration of this multiset (`enumerate`), and
`presentation_of_bound` gives the ideal and the isomorphism. The proof uses
no specialization at the Schur point, no comparison with the Macdonald
coefficient and no hypothesis on a resolution. -/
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

/-- If μ and ν are nonempty and the triple has Schur support, the
scheme-theoretic union tangent cone has a graded presentation in 𝒱_s.
Schur support gives ν ⊆ λ and |μ| + |ν| = |λ|, and `Generators.on_union`
places the monomial point on the union using Claim K; the rest is
`nonempty_presentation_of_onUnion`. The Littlewood–Richardson coefficient
may be greater than one. The presentation does not depend on a choice of
Macdonald polynomials. Through Claim K this result depends on the two
cited theorems of Haiman named in the module docstring. -/
theorem nonempty_presentation (hm : 0 < μ.size) (hn : 0 < ν.size)
    (h : SchurSupported μ ν lam) : Nonempty (Presentation μ ν lam) :=
  nonempty_presentation_of_onUnion hm hn h.diagrams_le.2 h.size (on_union h)

end MacdonaldFlow.Cone
