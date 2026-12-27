import StanleyConj.HookRibbonInitialFamilyLift
import StanleyConj.HookRibbonInitialSharedPlane

/-!
# Distance-family closure and triangular equations

Codex, *Exact prefix and circular counts*, §5 at
`prefix_count.md` at `6ea539c`, and
*The components of the circular degeneration for hooks*, §3 (3)–(4)
at `bdd_circular_loops.md` at `52e4bc7` (unpublished).
Here `puncturedFamily arrowLength (Zset a b)` is definitionally
`OffBlock.distanceFamily a b`.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo MvPolynomial

variable {a b : ℕ} {L R : List (ℕ × ℕ)}

/-- The scheme fibre of the affine closure at zero has ideal J,
including all scheme structure of the least-distance degeneration. -/
theorem distanceFamily_specialIdeal (a b : ℕ) :
    Ideal.map (atParameterZero _) (vanishingIdeal ℂ (puncturedFamily arrowLength (Zset a b))) =
      distanceIdeal a b :=
  map_atParameterZero_family _ _

/-- The entire product orbit forced in §4 lies in the closure of
the punctured distance family at parameter zero. -/
theorem orbitPair_mem_distanceClosure (h : distanceIdeal a b ≤ orbitIdeal _ L R)
    {x : NCoord (a+b+1) → ℂ} (hx : x ∈ orbitPair (a+b+1) L R) :
    overZero x ∈ zeroLocus ℂ (vanishingIdeal ℂ (puncturedFamily arrowLength (Zset a b))) :=
  overZero_mem_familyClosure (orbitPair_subset_of_distanceIdeal_le h hx)

/-- **The point for the off-block specialization.** The signed
matching at parameter zero lies on the affine closure as soon as
the ideal containment of §4 holds. -/
theorem signedMatching_mem_distanceClosure (h : distanceIdeal a b ≤ orbitIdeal _ L R) :
    overZero (signedMatching _ L R) ∈
      zeroLocus ℂ (vanishingIdeal ℂ (puncturedFamily arrowLength (Zset a b))) :=
  orbitPair_mem_distanceClosure h (signedMatching_mem_orbitPair _ _ _)

/-- Every equation on Z lifts on either line to a polynomial
relation of the punctured family with the given pure restriction
as its parameter-zero specialization. -/
theorem exists_pureRestriction_lift (pos : Bool)
    {f : MvPolynomial (NCoord (a+b+1)) ℂ} (hf : f ∈ Zideal a b) :
    ∃ g ∈ vanishingIdeal ℂ (puncturedFamily arrowLength (Zset a b)),
      atParameterZero _ g = pureRestriction _ pos f :=
  exists_family_relation (pureRestriction_mem_distanceIdeal pos hf)

end SymFun.HookRibbon.Circular
