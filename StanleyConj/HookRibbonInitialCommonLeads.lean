import StanleyConj.HookRibbonInitialPureRestriction
import StanleyConj.HookRibbonInitialOrbitSection

/-!
# The forbidden pure exponents lead in the intersection

Codex, `prefix_count.md` §§4–5 at 6ea539c (unpublished). Every pure
restriction of an original relation lies in the intersection of the
distance and orbit ideals. Applied to each pure line violation this
gives the required common leading terms.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial

variable {a b p : ℕ} {S T : Finset (LSite (a+b+1))} {pos : Bool}

/-- Pure restriction on the paired family is evaluation on one of
its factors. Both factors lie in Z with the appropriate physical
rank bounds. -/
theorem pureRestriction_mem_orbitIdeal (hs : LineFace a b S) (ht : LineFace b a T)
    (pos : Bool) {f : MvPolynomial (NCoord (a+b+1)) ℂ} (hf : f ∈ Zideal a b) :
    pureRestriction _ pos f ∈ orbitIdeal _ (label S) (label T) := by
  apply mem_vanishingIdeal_iff.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  have he : (fun c => if sitePos (coordSite c) = pos then linePair x y c else 0) =
      (if pos then x else y) := by
    funext c
    by_cases h : sitePos (coordSite c) = pos
    · cases pos <;> simp [linePair,h]
    cases pos
    · simp [h,matchingOrbit_zero hy c h]
    · simp [h,matchingOrbit_zero hx c h]
  rw [pureRestriction,comp_aeval_apply]
  simp only [apply_ite (aeval (linePair x y)),aeval_X,map_zero,he]
  apply mem_vanishingIdeal_iff.mp hf
  cases pos
  · exact matchingOrbit_mem_Zset (pos := false) ht hy
  · exact matchingOrbit_mem_Zset (pos := true) hs hx

/-- Every triangular restriction belongs to the two ideals at once. -/
theorem pureRestriction_mem_inf (hs : LineFace a b S) (ht : LineFace b a T)
    (pos : Bool) {f : MvPolynomial (NCoord (a+b+1)) ℂ} (hf : f ∈ Zideal a b) :
    pureRestriction _ pos f ∈ distanceIdeal a b ⊓ orbitIdeal _ (label S) (label T) :=
  ⟨pureRestriction_mem_distanceIdeal pos hf,pureRestriction_mem_orbitIdeal hs ht pos hf⟩

/-- Taking the part on a line leaves its own projected support
unchanged. All other coordinates have zero exponent. -/
theorem linePart_properties (pos : Bool) (d : NCoord p →₀ ℕ) :
    OnLine pos (linePart pos d) ∧ linePart pos d ≤ d ∧
      lineSupport pos (linePart pos d) = lineSupport pos d := by
  refine ⟨?_,?_,?_⟩
  · intro c hc
    rw [linePart,Finsupp.support_filter] at hc
    exact (mem_filter.mp hc).2
  · intro c
    rw [linePart,Finsupp.filter_apply]
    split <;> simp
  · ext e
    have hh : sitePos (coordSite (lineCoord pos e)) = pos := by
      have he (z : Site p) : coordSite (siteCoord z) = z := siteEquiv.left_inv z
      rw [lineCoord,he]
      cases pos <;> rfl
    simp [lineSupport,linePart,Finsupp.support_filter,hh]

/-- **Common leading exponents.** A violation on either line
leads in the intersection, with arbitrary additional factors
on either line and no compatibility requirement on the labels. -/
theorem exists_degree_inf_of_not_lineFace (hs : LineFace a b S) (ht : LineFace b a T)
    {d : NCoord (a+b+1) →₀ ℕ}
    (h : ¬LineFace (lineRank a b pos false) (lineRank a b pos true) (lineSupport pos d)) :
    ∃ f ∈ distanceIdeal a b ⊓ orbitIdeal _ (label S) (label T),
      f ≠ 0 ∧ (chainOrder _).degree f = d := by
  obtain ⟨hl,hle,he⟩ := linePart_properties pos d
  rw [← he] at h
  obtain ⟨f,hf,hn,hdeg⟩ := exists_degree_of_not_lineFace h
  have hf' : OnLine pos ((chainOrder _).degree f) := hdeg.symm ▸ hl
  obtain ⟨hn',he'⟩ := degree_restrict_coordinates (chainOrder _)
    (fun c => sitePos (coordSite c) = pos) hn hf'
  exact exists_degree_of_le (chainOrder _) (pureRestriction_mem_inf hs ht pos hf)
    hn' (he'.le.trans (hdeg.le.trans hle))

end SymFun.HookRibbon.Circular
