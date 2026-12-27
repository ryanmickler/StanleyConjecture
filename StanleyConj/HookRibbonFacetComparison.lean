import StanleyConj.HookRibbonLineMatchingSupport
import StanleyConj.HookRibbonLineTangentLift
import StanleyConj.HookRibbonInitialDistanceClosure
import StanleyConj.HookRibbonInitialPureLift
import StanleyConj.HookRibbonInitialTraversalCut
import StanleyConj.HookRibbonInitialVariation
import StanleyConj.HookRibbonOffBlockMatching
import StanleyConj.HookRibbonPrefixSignatureFacets

/-!
# Matching labels of the full standard planes

Take `p = a+b+1`. The prefix and ordinary circular complexes describe two
orders on the same matrix coordinates. To compare their facet counts it
suffices to show that a pair of largest line supports on which every
monomial is standard has compatible matching labels. Compatibility means
that the overlay has no closed component.

We apply *Exact prefix and circular counts*, §§4–5, unpublished
`prefix_count.md` at `6ea539c`. The proof uses the shear argument of
`bdd_circular_loops.md` at `52e4bc7`, §§2–3. The orbit comparison gives
the signed point of the distance limit. For each proposed closed
traversal, the tangent argument concerns only entries across the
corresponding cut. The specialization in
`OffBlock.exists_field_of_distanceFamily` uses derivations and Krull
intersection. No smoothness assertion for the total family is required.

The argument is outlined in `notes/hook_family/refined_equivariant.md`,
“Why the top face counts agree”.
-/

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial Tours OffBlock

variable {a b : ℕ}

/-- At parameter zero use the matching matrices with signs `+1` and `-1`
on the two lines. Every tangent to the total distance family restricts to a
solution of each line's linearized square-zero and rank equations. The two
diagonal conjugations lift the pure line equations modulo the square of
the parameter, which suffices even for a tangent varying the parameter. -/
theorem equations_of_distance_tangent {S T : Finset (LSite (a+b+1))}
    (hs : S ∈ supports (a+b+1) a b) (ht : T ∈ supports (a+b+1) b a)
    {v : Option (NCoord (a+b+1)) → ℂ}
    (hv : FamilyTangent (vanishingIdeal ℂ (distanceFamily a b))
      (overZero (signedMatching _ (label S) (label T))) v) :
    Matching.TangentEquations (label S) (lineVariation true (fun i => v (some i))) ∧
    Matching.TangentEquations (label T) (lineVariation false (fun i => v (some i))) := by
  -- Restrict to one line, then include its coordinates in the total family.
  let π (pos : Bool) := (rename some).comp (pureRestriction (a+b+1) pos)
  have hπ (pos : Bool) (i : NCoord (a+b+1)) :
      π pos (X i) = if sitePos (coordSite i) = pos then X (some i) else 0 := by
    by_cases he : sitePos (coordSite i) = pos <;> simp [π,pureRestriction,he]
  exact ⟨hv.triangular rfl (show FullLine a b true S from hs) one_ne_zero
      (lineVariation_signedMatching_true S T) (π true) (hπ true) (fun _ h =>
        pureRestriction_add_sq_mem true h),
    hv.triangular rfl (show FullLine a b false T from ht) (neg_ne_zero.mpr one_ne_zero)
      (lineVariation_signedMatching_false S T) (π false) (hπ false) (fun _ h =>
        pureRestriction_add_sq_mem false h)⟩

/-- In the distance family the rescaled `A` matrix has rank at most `a`.
Writing the defining rank bound in `distanceMatrix` coordinates lets the
block argument use it over a field obtained by specialization. -/
theorem distanceFamily_rank (z : Option (NCoord (a+b+1)) → ℂ) (hz : z ∈ distanceFamily a b) :
    (distanceMatrix matrixDistance none (fun i j => some (.A i j)) z).rank ≤ a := by
  have h : distanceMatrix matrixDistance none (fun i j => some (.A i j)) z =
      matA (distanceData z) := by
    ext i j
    simp only [distanceMatrix, Matrix.of_apply, matA, distanceData, arrowLength_A,
      matrixDistance, Nat.dist]
  rw [h]
  exact hz.2.2.2.1

/-- **A full standard plane has compatible matching labels.** For the chain
order on `Zideal a b`, suppose every monomial on a pair of largest line
supports is standard. The matching orbit comparison then puts the signed
pair in the closure of the distance family at parameter zero.

If a traversal were closed, the shears would span the restrictions of
tangent vectors to the entries across its cut. The specialization lemma
sets those entries to zero over a field with nonzero parameter while
preserving the two sets of nonvanishing matching minors. The rank bound
forces the two counts of `A` arrows on the traversal to agree. The parity
obstruction excludes such a traversal, which proves compatibility. -/
theorem standardPlanesCompatible_holds (a b : ℕ) : StandardPlanesCompatible a b := by
  intro S hs T ht hp
  let w := overZero (signedMatching (a+b+1) (label S) (label T))
  -- All powers on the plane enter the orbit comparison here.
  have hw : ∀ f ∈ vanishingIdeal ℂ (distanceFamily a b), aeval w f = 0 :=
    signedMatching_mem_distanceClosure (distanceIdeal_le_orbitIdeal hs ht hp)
  have hw₁ := lineVariation_signedMatching_true S T
  have hw₂ := lineVariation_signedMatching_false S T
  apply LoopParity.compatible_of_balance
  intro C J σ _ _ _ top bot
  -- The second line uses the reflected order of physical row indices.
  let x (j : Fin (a+b+1)) := decide (j ∈ C)
  let y (i : Fin (a+b+1)) := decide (i ∈ univ.image fun k => (J k).rev)
  have hb : ∀ i, crossing x y i → w i = 0 := by
    rintro (_ | (_ | _)) hi
    · contradiction
    · rename_i i j
      exact (signedMatching_zero_of_traversal_cut top bot
        (show x j ≠ y i from Ne.symm (by simpa [crossing] using hi))).1
    · rename_i j i
      exact (signedMatching_zero_of_traversal_cut top bot
        (show x j ≠ y i from by simpa [crossing] using hi)).2
  -- We need the tangent variations only on the crossing entries that vanish at w.
  have hspan : VectorSpanOn (vanishingIdeal ℂ (distanceFamily a b)) w none
      (crossing x y) shearField :=
    vectorSpanOn_of_tangentEquations rfl hw₁ hw₂ _ rfl hb _
      (fun _ _ hv => equations_of_distance_tangent hs ht hv)
  -- The field and point may depend on the traversal. The global rank bound does not.
  obtain ⟨F,_,_,z,he,hb',hu,hz⟩ := exists_field_of_distanceFamily w hw rfl x y hb hspan
  apply balance_of_distance_specialization rfl hs ht C J σ top bot
    (distanceFamily_rank (a := a) (b := b)) (w := w) rfl
    (matching_support one_ne_zero (neg_ne_zero.mpr one_ne_zero) hw₁ hw₂) he _ hu hz
  intro i c hc
  apply hb'
  have hy : y (J i).rev = true := decide_eq_true (mem_image_of_mem _ (mem_univ i))
  simp [crossing,hy,x,hc]

/-- **Facet count in all ranks.** The full standard planes for the chain
order are counted by the prefix facets. Compatibility identifies these
planes with the ordinary circular facets. This gives equality of the two
top face counts. The comparison in all degrees also needs the lower
endpoints of the intervals, as in `HookRibbonNonnegativity`. -/
theorem prefixFacets_card_eq_circularFacets (a b : ℕ) :
    (prefixFacets a b).card = (circularFacets a b).card :=
  (standardPlanesCompatible_holds a b).card_eq

end SymFun.HookRibbon.Circular
