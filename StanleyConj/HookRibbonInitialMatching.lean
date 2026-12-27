import StanleyConj.HookRibbonInitialOrbit
import StanleyConj.HookRibbonInitialPotential

/-!
# Reduction of facet exclusion to matching lifts and one-line orbits

Codex, `bdd_circular_loops.md` §5 and `bdd_circular_facets.md` §§4–5 at
52e4bc7. The only coupled geometric input here is a single polynomial
path at the two signed matching matrices. A compatible overlay gives the
independent rescalings, and the transvection construction gives the two
orbits.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset UnionCorr.Window.AidealAux

variable {p a b : ℕ} {L R : List (ℕ × ℕ)}

/-- Diagonal conjugation, given the multipliers of the individual
vertices on the physical alternating line. -/
def vertexScale (u : ℕ → ℂˣ) (v : NCoord p → ℂ) (c : NCoord p) :=
  ((u (arrowEnds c).2 / u (arrowEnds c).1 : ℂˣ) : ℂ) * v c

/-- The matrix torus of Z includes the physical diagonal conjugations. -/
theorem vertexScale_mem (u : ℕ → ℂˣ) {v : NCoord (a+b+1) → ℂ} (hv : v ∈ Zset a b) :
    vertexScale u v ∈ Zset a b := by
  let τ : GBasis (a+b+1) → ℂˣ
    | .row r => u (2*r.val+1)
    | .col s => (u (2*s.val))⁻¹
    | .beta => 1
  have he : vertexScale u v = torusAct wN τ v := by
    funext c
    unfold vertexScale torusAct
    congr 2
    have hsingle (i : GBasis (a+b+1)) : chiU (Finsupp.single i 1) τ = τ i := by
      rw [chiU,Finsupp.prod_single_index (by simp),zpow_one]
    cases c <;>
      simp only [wN,wP,NCoord.toCoord,tt,chiU_sub,chiU_add,row,col,bet,hsingle,τ,arrowEnds] <;>
      simp [div_eq_mul_inv,mul_comm]
  exact he.symm ▸ Zset_stable τ hv

/-- Constant diagonal conjugation acts on polynomial lifts. -/
theorem DistanceLift.scale (u : ℕ → ℂˣ) {v : NCoord (a+b+1) → ℂ}
    (h : DistanceLift a b v) : DistanceLift a b (vertexScale u v) := by
  obtain ⟨W,h0,hw⟩ := h
  refine ⟨fun c => Polynomial.C ((u (arrowEnds c).2 / u (arrowEnds c).1 : ℂˣ) : ℂ) * W c,
    fun c => by simp [vertexScale,h0],fun z hz => ?_⟩
  convert vertexScale_mem u (hw z hz) using 1
  funext c
  simp only [vertexScale,Polynomial.eval_mul,Polynomial.eval_C]
  ring

/-- A matching matrix on one line. Coefficients are indexed by the
physical edge, and the second list is reflected before lookup. -/
def lineSeed (pos : Bool) (L : List (ℕ × ℕ)) (u : ℕ × ℕ → ℂˣ) (c : NCoord p) : ℂ :=
  if sitePos (coordSite c) = pos ∧ arrowEdge c ∈ (if pos then L else reflectedEdges p L)
    then u (arrowEdge c) else 0

/-- The signed pair from the path construction, before removing the
minus signs on the second matching. -/
def signedMatching (p : ℕ) (L R : List (ℕ × ℕ)) : NCoord p → ℂ :=
  linePair (lineSeed true L (fun _ => 1)) (lineSeed false R (fun _ => -1))

/-- Membership of the two finite matching lists is decidable. -/
instance {L R : List (ℕ × ℕ)} {c : NCoord p} : Decidable (MatchedArrow L R c) := by
  unfold MatchedArrow
  infer_instance

/-- Each matched arrow has the prescribed sign and every other entry vanishes. -/
theorem signedMatching_apply (L R : List (ℕ × ℕ)) (c : NCoord p) :
    signedMatching p L R c =
      if MatchedArrow L R c then (if sitePos (coordSite c) then (1 : ℂ) else -1) else 0 := by
  cases hs : sitePos (coordSite c) <;>
    simp [signedMatching,linePair,lineSeed,MatchedArrow,hs]

/-- A lift at a single signed matching pair gives lifts for all
independent nonzero weights on all arcs on both lines. -/
theorem DistanceLift.rescale_matching (hc : compatible (a+b+1) L R = true)
    (h : DistanceLift a b (signedMatching _ L R)) (u v : ℕ × ℕ → ℂˣ) :
    DistanceLift a b (linePair (lineSeed true L u) (lineSeed false R v)) := by
  obtain ⟨g,hg⟩ := compatible_units hc u (fun e => -v e)
  have he : vertexScale g (signedMatching (a+b+1) L R) =
      linePair (lineSeed true L u) (lineSeed false R v) := by
    funext c
    by_cases hm : MatchedArrow L R c
    · rw [vertexScale,hg c hm,signedMatching_apply]
      cases hs : sitePos (coordSite c) <;>
        simp [linePair,lineSeed,hs,MatchedArrow] at hm ⊢
    · rw [vertexScale,signedMatching_apply,ite_eq_right hm,mul_zero]
      cases hs : sitePos (coordSite c) <;> simp [MatchedArrow,hs] at hm <;>
        simp [linePair,lineSeed,hs,hm]
  rw [← he]
  exact h.scale g

/-- The family obtained from the matching by independent nonzero
arc weights followed by triangular elementary changes on this line. -/
def matchingOrbit (p : ℕ) (pos : Bool) (L : List (ℕ × ℕ)) : Set (NCoord p → ℂ) :=
  {x | ∃ u : ℕ × ℕ → ℂˣ, LineOrbit pos (lineSeed pos L u) x}

/-- A compatible matching lift gives the entire product of the two
independently scaled orbits in the least-distance limit. -/
theorem DistanceLift.matching_orbits (hc : compatible (a+b+1) L R = true)
    (h : DistanceLift a b (signedMatching _ L R))
    (x) (hx : x ∈ matchingOrbit (a+b+1) true L)
    (y) (hy : y ∈ matchingOrbit (a+b+1) false R) :
    DistanceLift a b (linePair x y) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  exact (h.rescale_matching hc u v).orbits hu hv

/-- The one-line statement from the endpoint and diagonal comparisons
in the facets note. Test only relations on the matching orbit of
the support's own label. Proved as `lineOrbitStandard_holds` in
`HookRibbonInitialRectangleDiagonal`. -/
def LineOrbitStandard (p r s : ℕ) (pos : Bool) : Prop :=
  ∀ S ∈ supports p r s, ∀ d : NCoord p →₀ ℕ, lineSupport pos d ⊆ S →
    StandardAt (chainOrder p) (matchingOrbit p pos (label S)) (linePart pos d)

/-- The coupled statement at signed representatives. One path is
required per compatible pair of labels, before varying either orbit.
Proved as `matchingLifts_holds` in `HookRibbonInitialPathCompletion`. -/
def MatchingLifts (a b : ℕ) : Prop :=
  ∀ S ∈ supports (a+b+1) a b, ∀ T ∈ supports (a+b+1) b a,
    compatible (a+b+1) (label S) (label T) = true →
    DistanceLift a b (signedMatching _ (label S) (label T))

/-- **All-rank orbit reduction.** The two independent one-line tests
and one lift per matching pair exclude every positive power of
every facet product in the chain order. -/
theorem excludeFacetPowers_of_matchingLifts (hl : MatchingLifts a b)
    (h₁ : LineOrbitStandard (a+b+1) a b true) (h₂ : LineOrbitStandard (a+b+1) b a false) :
    ExcludeFacetPowers a b := by
  intro U hu n hn
  obtain ⟨⟨S,T⟩,hst,rfl⟩ := mem_image.mp hu
  obtain ⟨hst,hc⟩ := mem_filter.mp hst
  obtain ⟨hs,ht⟩ := mem_product.mp hst
  let d := n • siteExponent (S.disjSum T)
  have he (pos : Bool) : lineSupport pos d = lineSupport pos (siteExponent (S.disjSum T)) := by
    unfold d lineSupport
    rw [Finsupp.support_smul_eq hn.ne']
  have hs' : lineSupport true d ⊆ S := by
    rw [he,lineSupport_siteExponent_left]
    simp
  have ht' : lineSupport false d ⊆ T := by
    rw [he,lineSupport_siteExponent_right]
    simp
  have hp := hl S hs T ht hc
  exact standardAt_of_distance_products (hp.matching_orbits hc) (h₁ S hs d hs') (h₂ T ht d ht')

end SymFun.HookRibbon.Circular
