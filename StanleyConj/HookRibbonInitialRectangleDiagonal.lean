import StanleyConj.HookRibbonInitialWindowZeros

/-!
# Simultaneous diagonal degeneration and facet exclusion

Codex, `bdd_circular_facets.md` §§2–5 at 52e4bc7 (unpublished). We
obtain the coordinate plane in the diagonal limit of the weak rank locus
for every support. Together with the kernel, endpoint and path
constructions this gives the geometric upper bound for all ranks.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial
open scoped MonomialOrder

variable {p a b : ℕ} {S : Finset (LSite p)} {d : NCoord p →₀ ℕ}
  {f : MvPolynomial (NCoord p) ℂ}

/-- The support plane uses only variables of the original line. -/
theorem onLine_of_plane (h : d.support ⊆ S.image (lineCoord true)) : OnLine true d := by
  intro c hc
  obtain ⟨e,_,rfl⟩ := mem_image.mp (h hc)
  change sitePos (coordSite (siteCoord (Sum.inl e))) = true
  have he (z : Site p) : coordSite (siteCoord z) = z := siteEquiv.left_inv z
  rw [he]
  rfl

/-- On the original line, minimizing the cost of the diagonal
limit at fixed degree maximizes the full-square product score. -/
theorem sqScore_onLine (h : OnLine true d) :
    Finsupp.weight diagonalCost d + sqScore d = p*p*d.degree := by
  rw [← diagonalCost_add d]
  congr 1
  rw [sqScore,productScore,Finsupp.weight_apply,Finsupp.weight_apply]
  apply Finset.sum_congr rfl
  intro c hc
  have he : sqProduct c = indexProduct c := by
    have hp := h c hc
    have aux (t : Bool) (i j : Fin p) (ht : sitePos (coordSite (sqCell t i j)) = true) :
        sqProduct (sqCell t i j) = indexProduct (sqCell t i j) := by
      rw [sqProduct_cell,indexProduct,sqCell,lineArrow_entry true t _ _ ((lineEntry_on_iff _ _ _ _).mp ht)]
    cases c with
    | A i j => exact aux false i j hp
    | B i j => exact aux true i j hp
  exact congrArg (fun x : ℕ => d c • x) he

/-- Drop variables off the line and keep the ordinary degree of
a specified term. The result is again a relation on the weak locus. -/
theorem lineUpper_piece (hf : f ∈ vanishingIdeal ℂ (lineUpper true S)) (n : ℕ) :
    ∃ g ∈ vanishingIdeal ℂ (lineUpper true S), ∀ e : NCoord p →₀ ℕ,
      e ∈ g.support ↔ e ∈ f.support ∧ OnLine true e ∧ e.degree = n := by
  classical
  let F := aeval (fun c => if sitePos (coordSite c) = true then
    (X c : MvPolynomial (NCoord p) ℂ) else 0) f
  have hh : F ∈ vanishingIdeal ℂ (lineUpper true S) := by
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    have he : (fun c => if sitePos (coordSite c) = true then x c else 0) = x := by
      funext c
      split
      next => rfl
      next h => exact (hx.1 c h).symm
    unfold F
    rw [comp_aeval_apply]
    simp only [apply_ite (aeval x),aeval_X,map_zero,he]
    exact mem_vanishingIdeal_iff.mp hf x hx
  refine ⟨_,weightPiece_mem (w := fun _ => 1) (fun _ hx z _ => lineUpper_dilate hx z) hh n,?_⟩
  intro e
  rw [mem_support_weightPiece,weight_const_one,mem_support_iff,mem_support_iff]
  unfold F
  rw [coeff_aeval_kill]
  unfold OnLine
  split
  next h => exact ⟨fun ⟨hc,hd⟩ => ⟨hc,h,hd⟩,fun ⟨hc,_,hd⟩ => ⟨hc,hd⟩⟩
  next h => exact ⟨fun he => (he.1 rfl).elim,fun he => (h he.2.1).elim⟩

/-- No term of minimum cost in a relation on the weak locus is
supported on the prescribed plane. The final comparison of `sqOrder`
makes a term on that plane lead if any such minimum term exists. -/
theorem lineUpper_minimum (hf : f ∈ vanishingIdeal ℂ (lineUpper true S))
    (hd : d ∈ f.support)
    (hm : ∀ e ∈ f.support, Finsupp.weight diagonalCost d ≤ Finsupp.weight diagonalCost e) :
    ¬ d.support ⊆ S.image (lineCoord true) := by
  intro hs
  let T := S.image (lineCoord true)
  let m := sqOrder T
  obtain ⟨g,hg,he⟩ := lineUpper_piece hf d.degree
  have hl := onLine_of_plane hs
  have hd' := (he d).mpr ⟨hd,hl,rfl⟩
  have hn : g ≠ 0 := fun h => by simp [h] at hd'
  let e := m.degree g
  have he' : e ∈ g.support := m.degree_mem_support hn
  obtain ⟨het,hel,hed⟩ := (he e).mp he'
  have hscore : sqScore e ≤ sqScore d := by
    have h₁ := sqScore_onLine hl
    have h₂ := sqScore_onLine hel
    rw [hed] at h₂
    have := hm _ het
    omega
  have hc : insideCount T e < insideCount T d := by
    rw [(insideCount_eq T d).2.mpr hs,← hed]
    exact (insideCount_eq T e).1.lt_of_ne fun h =>
      lineUpper_avoids S g hg hn ((insideCount_eq T e).2.mp h)
  exact (m.le_degree hd').not_gt (sqOrder_lt hed (hscore.lt_or_eq.imp_right fun h => ⟨h,hc⟩))

/-- **Simultaneous diagonal degeneration, all supports.** The plane
of S lies in the diagonal limit for all the weak column interval
and corner ranks at once. -/
theorem rectangleDiagonal_holds (S : Finset (LSite p)) : RectangleDiagonal S := by
  intro x hx f hf n hn
  rw [eval_weightPiece]
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd,he⟩ := mem_filter.mp hd
  have hh := lineUpper_minimum hf hd (by rw [he]; exact hn)
  obtain ⟨c,hc,hc'⟩ := Finset.not_subset.mp hh
  have hz : powerValue d x = 0 := by
    apply prod_eq_zero (mem_univ c)
    rw [hx c hc',zero_pow (Finsupp.mem_support_iff.mp hc)]
  rw [hz,mul_zero]

/-- The one-line orbit test holds for both orientations in all ranks. -/
theorem lineOrbitStandard_holds (p a b : ℕ) (pos : Bool) :
    LineOrbitStandard p a b pos :=
  lineOrbitStandard_of_rectangles pos (fun S _ => rectangleDiagonal_holds S)
    (fun _ hs => rectangleComparison_holds (mem_filter.mp hs).2)

/-- **Geometric upper bound, all ranks.** No positive power of a
facet monomial is the leading monomial of a nonzero relation of
the reduced circular ideal in the chain order. -/
theorem excludeFacetPowers_holds (a b : ℕ) : ExcludeFacetPowers a b :=
  excludeFacetPowers_of_diagonal fun S _ => rectangleDiagonal_holds S

end SymFun.HookRibbon.Circular
