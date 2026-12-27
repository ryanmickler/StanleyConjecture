import StanleyConj.HookRibbonInitialIncomingFamily
import StanleyConj.HookRibbonInitialPathCompletion

/-!
# Transfer from the one-matrix corner orbit comparison

Codex, `bdd_circular_chains.md` §4, proof of Lemma 5 and
`bdd_circular_facets.md` §4 (5), both at 52e4bc7 (unpublished). Apply a
single-matrix comparison twice with fixed outgoing kernel bases. No
comparison for pairs of matrices is needed.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix MvPolynomial

variable {p a b : ℕ} {S : Finset (LSite p)} {pos : Bool} {x : NCoord p → ℂ}

/-- Containment in every set containing V and stable under affine
specialization. The elementary moves in the proof of Lemma 5 are
of this form. -/
def affineLimits {E : Type} [AddCommGroup E] [Module ℂ E] (V : Set E) : Set E :=
  {x | ∀ P : E → Prop, (∀ a ∈ V, P a) →
    (∀ a b : E, (∀ z : ℂ, z ≠ 0 → P (a + z • b)) → P a) → P x}

/-- The single-matrix rank comparison needed here. The columns
are read from right to left and rows from top to bottom. With shift
d the number of available rays for an incoming suffix beginning at
l is counted from l+d. -/
def CornerComparison (p : ℕ) : Prop :=
  ∀ (I : Finset (Fin p)) (J : Fin p → Fin p) (d : ℕ), Set.InjOn J ↑I →
    ∀ M : Matrix (Fin p) (Fin p) ℂ,
    (∀ l u, u < p → (rectPad M true l u).rank ≤ endCount I J (l+d) u) →
    M ∈ affineLimits (incomingFamily I J d)

/-- Independent specializations of the two blocks give a simultaneous
specialization. -/
theorem affineLimits_pair (V : Bool → Set (Matrix (Fin p) (Fin p) ℂ)) (M : LineBlocks p)
    (h : ∀ t, M t ∈ affineLimits (V t)) :
    M ∈ affineLimits {B : LineBlocks p | ∀ t, B t ∈ V t} := by
  intro P hp ha
  let pair (A B : Matrix (Fin p) (Fin p) ℂ) : LineBlocks p := fun t => if t then B else A
  have e : M = pair (M false) (M true) := by funext t; cases t <;> rfl
  rw [e]
  apply h false (fun A => P (pair A (M true)))
  · intro A hA
    apply h true (fun B => P (pair A B))
    · intro B hB
      apply hp
      intro t
      cases t
      · exact hA
      · exact hB
    · intro B C hC
      apply ha _ (pair 0 C)
      intro z hz
      have he : pair A B + z • pair 0 C = pair A (B + z • C) := by
        funext t
        cases t <;> simp [pair]
      rw [he]
      exact hC z hz
  · intro A B hB
    apply ha _ (pair B 0)
    intro z hz
    have he : pair A (M true) + z • pair B 0 = pair (A + z • B) (M true) := by
      funext t
      cases t <;> simp [pair]
    rw [he]
    exact hB z hz

/-- Corner dominance on the full matrix implies the required
limits of the two separate incoming blocks. -/
theorem KernelEnds.incoming_limits {t : Bool} {J : Fin p → Fin p}
    (hJ : KernelEnds S (!t) J) (hs : LineFace a b S)
    (hx : x ∈ lineExact pos S) (hc : CornerComparison p) :
    localBlocks pos x t ∈ affineLimits (incomingFamily (markedColumns S (!t))ᶜ J t.toNat) := by
  apply hc
  · intro i hi j hj he
    have hi' := mem_compl.mp hi
    have hj' := mem_compl.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact (hJ.separate hx hi' hj' h he).elim
    · exact h
    · exact (hJ.separate hx hj' hi' h he.symm).elim
  · intro l u hu
    simpa only [Bool.not_not] using hJ.dominates hs hx l u hu

/-- The one-square orbit comparison suffices for (5) on every
line face. All interval and mixed rank conditions, normalization of
the kernel vectors and projections have been accounted for. -/
theorem rectangleComparison_of_corner (hs : LineFace a b S) (hc : CornerComparison p) :
    RectangleComparison S := by
  intro x hx
  choose J hJ using kernelEnds_exist hx
  choose K hK hfix using fun t => (hJ t).restore hx
  let V (t : Bool) := incomingFamily (markedColumns S (!t))ᶜ (J (!t)) t.toNat
  have hm := affineLimits_pair V (localBlocks true x)
    fun t => (hJ (!t)).incoming_limits (t := t) hs hx hc
  have he : restoreLine true S K (localBlocks true x) = x := by
    funext c
    rw [restoreLine,readLine]
    split
    next h =>
      rw [hfix,localBlocks,Matrix.of_apply,lineEntry_site,← h,lineArrow]
      have he : siteCoord (coordSite c) = c := siteEquiv.right_inv c
      refine Eq.trans ?_ (congrArg x he)
      cases hq : coordSite c
      · rfl
      · rw [hq] at h
        contradiction
    next h => exact (hx.1.1 c h).symm
  rw [← he]
  apply hm (fun M => restoreLine true S K M ∈
    zeroLocus ℂ (vanishingIdeal ℂ (endpointFamily true S)))
  · intro M hM
    exact mem_zeroLocus_iff.mpr fun f hf =>
      mem_vanishingIdeal_iff.mp hf _ (restoreLine_mem true hK hM)
  · exact fun _ _ h => restoreLine_specialize h

/-- Facet exclusion from simultaneous diagonal inclusion and a
single ordinary matrix orbit comparison. -/
theorem excludeFacetPowers_of_corner
    (hd : ∀ S ∈ supports (a+b+1) a b ∪ supports (a+b+1) b a, RectangleDiagonal S)
    (hc : CornerComparison (a+b+1)) : ExcludeFacetPowers a b := by
  apply excludeFacetPowers_of_rectangle_tests hd
  intro S hS
  rcases mem_union.mp hS with h|h <;> exact rectangleComparison_of_corner (mem_filter.mp h).2 hc

end SymFun.HookRibbon.Circular
