import StanleyConj.HookRibbonInitialLineDilation
import StanleyConj.HookRibbonInitialEndpointWeight

/-!
# The one-line comparison after the distance limit

Codex, `bdd_circular_facets.md` §§4–5 at 52e4bc7 (unpublished). The two
limits below use only ordinary coefficient extraction. There is no
assumption about a Gröbner basis, radicality, a tie comparison on the
sites, or the order in which the two lines are interleaved.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial

variable {p r s : ℕ} {pos : Bool} {L : List (ℕ × ℕ)}

/-- The endpoint limit of the matching, with the degree specifying
a sufficiently separated sequence of powers. -/
def matchingLimit (p : ℕ) (pos : Bool) (L : List (ℕ × ℕ)) (D : ℕ) :=
  weightLimit (endpointWeight (endpointScale D)) (matchingOrbit p pos L)

/-- **Successive comparisons.** Every relation on the matching orbit
has a relation on the subsequent diagonal limit with exactly the same
coefficient at its leading monomial. -/
theorem matchingOrbit_leading_coeff {f : MvPolynomial (NCoord p) ℂ}
    (hf : f ∈ vanishingIdeal ℂ (matchingOrbit p pos L)) :
    let d := (chainOrder p).degree f
    ∃ g ∈ vanishingIdeal ℂ (weightLimit diagonalCost (matchingLimit p pos L d.degree)),
      coeff d g = coeff d f := by
  intro d
  let w := endpointWeight (p := p) (endpointScale d.degree)
  let F := weightPiece arrowLength (totalLength d) (weightPiece (fun _ => 1) d.degree f)
  let G := weightPiece w (Finsupp.weight w d) F
  have hF : F ∈ vanishingIdeal ℂ (matchingOrbit p pos L) :=
    matchingOrbit_degree_length hf _ _
  have hmin (e) (he : e ∈ F.support) :
      Finsupp.weight w d < Finsupp.weight w e ∨ Finsupp.weight w d = Finsupp.weight w e ∧
      Finsupp.weight diagonalCost d ≤ Finsupp.weight diagonalCost e := by
    simp only [F,mem_support_weightPiece,weight_const_one] at he
    exact chainOrder_endpoint_diagonal ((chainOrder p).le_degree he.1.1) he.1.2 he.2
  have hG : G ∈ vanishingIdeal ℂ (matchingLimit p pos L d.degree) :=
    weightPiece_mem_limit hF fun e he => (hmin e he).elim (·.le) (·.1.le)
  refine ⟨weightPiece diagonalCost (Finsupp.weight diagonalCost d) G,
    weightPiece_mem_limit hG ?_,?_⟩
  · intro e he
    obtain ⟨he,heq⟩ := (mem_support_weightPiece e).mp he
    exact ((hmin e he).resolve_left (fun h => h.ne heq.symm)).2
  · simp only [G,F,coeff_weightPiece,weight_const_one,totalLength,↓reduceIte]

/-- The coordinate plane of a line support in physical coordinates. -/
def sitePlane (pos : Bool) (S : Finset (LSite p)) : Set (NCoord p → ℂ) :=
  {x | ∀ c, c ∉ S.image (lineCoord pos) → x c = 0}

/-- All coordinates of the line part occur on the given plane. -/
theorem linePart_support_subset {S : Finset (LSite p)} {d : NCoord p →₀ ℕ}
    (h : lineSupport pos d ⊆ S) :
    (linePart pos d).support ⊆ S.image (lineCoord pos) := by
  intro c hc
  rw [linePart,Finsupp.support_filter] at hc
  obtain ⟨hd,hc⟩ := mem_filter.mp hc
  have he : lineCoord pos (lineArrow c) = c := by
    rw [← hc,lineCoord,lineArrow]
    conv => rhs; rw [← siteEquiv.right_inv c]
    change _ = siteCoord (coordSite c)
    cases coordSite c <;> rfl
  refine mem_image.mpr ⟨lineArrow c,h ?_,he⟩
  exact mem_filter.mpr ⟨mem_univ _,he.symm ▸ hd⟩

/-- Coordinate plane inclusion suffices for every exponent on S,
with the endpoint separation required only in its own degree. -/
theorem standardAt_of_lineLimit {S : Finset (LSite p)} {d : NCoord p →₀ ℕ}
    (h : lineSupport pos d ⊆ S)
    (hv : sitePlane pos S ⊆ weightLimit diagonalCost
      (matchingLimit p pos L (linePart pos d).degree)) :
    StandardAt (chainOrder p) (matchingOrbit p pos L) (linePart pos d) := by
  intro f hf hn he
  obtain ⟨g,hg,hc⟩ := matchingOrbit_leading_coeff hf
  rw [he] at hg hc
  apply (chainOrder p).coeff_degree_ne_zero_iff.mpr hn
  rw [he,← hc]
  refine coeff_eq_zero_on_plane (fun c => c ∈ S.image (lineCoord pos)) ?_ hg
    (fun _ hc => linePart_support_subset h hc)
  intro z
  exact hv fun _ hn => ite_eq_right hn

/-- Reduction for either orientation. A common family V between the
two degenerations may be chosen separately for each support. -/
theorem lineOrbitStandard_of_limits
    (h : ∀ S ∈ supports p r s, ∃ V : Set (NCoord p → ℂ),
      (∀ D, V ⊆ matchingLimit p pos (label S) D) ∧
      sitePlane pos S ⊆ weightLimit diagonalCost V) :
    LineOrbitStandard p r s pos := by
  intro S hs d hd
  obtain ⟨V,hv,hdiag⟩ := h S hs
  apply standardAt_of_lineLimit hd
  intro x hx f hf n hn
  exact hdiag hx f (mem_vanishingIdeal_iff.mpr fun v h' =>
    mem_vanishingIdeal_iff.mp hf v (hv _ h')) n hn

end SymFun.HookRibbon.Circular
