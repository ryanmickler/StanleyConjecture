import StanleyConj.HookRibbonConnectedEscape
import StanleyConj.HookRibbonConnectedGridRank
import StanleyConj.HookRibbonToursPhysicalArcs

/-!
# Closed physical circuits and compatibility

We identify the executable component scan with the absence of a nonempty
invariant colouring away from the two extra starts. This is the physical
test used in GPT Astra 6.3, unpublished `bdd_circular_intervals.md` at
`52e4bc7`, §6, Proposition 8, and `residual_tour.md` at `2253b1a`, §2,
Lemma 2. It only uses largest supports, without a rank sum restriction.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular Circular.Tours

variable {p a b i j : ℕ} {S L R : Finset (LSite p)}

/-- A physical transition is exactly a nonzero reflected mate,
in the local indexing of the opposite grid. -/
theorem mirror_mate_iff (hs : S ∈ supports p a b) (hi : i < p) (hj : j < p) :
    mirror p (mate a S (i+1)) = j+1 ↔ arcAt p (label S) i j := by
  rw [← exitPos_iff_arcAt_general hs hi hj,mate_succ]
  unfold mirror
  split <;> omega

/-- Compatibility excludes any nonempty colouring of the doubled
matchings constant across arcs and avoiding both extra starts. -/
theorem escape_of_compatible (hl : L ∈ supports p a b) (hr : R ∈ supports p b a)
    (hc : compatible p (label L) (label R)) : Escape p (mate a L) (mate b R) := by
  classical
  intro P Q zp zq left right
  let C (s : Bool) := if s then Q else P
  let U := ((univ : Finset Bool) ×ˢ range p).filter fun w => C w.1 (w.2+1)
  have mem (s : Bool) (i : ℕ) : (s,i) ∈ U ↔ i < p ∧ C s (i+1) := by simp [U]
  have none (s : Bool) (k : ℕ) (hk : k ∈ range (p+1)) : ¬C s k := by
    intro col
    have ne : U.Nonempty := by
      cases k with
      | zero => cases s; exact (zp col).elim; exact (zq col).elim
      | succ i => exact ⟨_,(mem s i).mpr ⟨by have := mem_range.mp hk; omega,col⟩⟩
    apply no_closed_physical hc U ne
    · rintro ⟨t,i⟩ hu
      exact ((mem t i).mp hu).1
    rintro ⟨t,i⟩ hu
    obtain ⟨hi,hc'⟩ := (mem t i).mp hu
    have hi' := mem_range.mpr (show i+1 < p+1 by omega)
    let j := mirror p ((if t then mate b R else mate a L) (i+1))
    have hj : j ∈ range (p+1) := by
      unfold j
      apply mirror_mem
      split <;> exact mate_mem _ _ _
    have c : C (!t) j := by
      cases t
      · exact (left _ hi').mp hc'
      · exact (right _ hi').mp hc'
    have nj : j ≠ 0 := by
      intro eq
      rw [eq] at c
      cases t; exact zq c; exact zp c
    have lt : j-1 < p := by have := mem_range.mp hj; omega
    have e : j = j-1+1 := by omega
    refine ⟨j-1,(mem (!t) _).mpr ⟨lt,by rwa [← e]⟩,?_⟩
    cases t
    · exact (mirror_mate_iff hl hi lt).mp e
    · exact (mirror_mate_iff hr hi lt).mp e
  exact fun i hi => ⟨none false i hi,none true i hi⟩

/-- A descending distance to an extra start certifies the original
component scan after converting local indices to physical positions. -/
theorem compatible_of_escape (hl : L ∈ supports p a b) (hr : R ∈ supports p b a)
    (h : Escape p (mate a L) (mate b R)) : compatible p (label L) (label R) := by
  obtain ⟨d,dec⟩ := h.height (grid_double hl) (grid_double hr)
  let f := fun w : Blank p => physicalX p w.1 w.2.val
  let g := fun w : Blank p => d (w.1,w.2.val+1)
  have inj : Function.Injective f := physicalX_injective
  apply compatible_of_height L R (Function.extend f g (fun _ => 0))
  intro s i j arc
  change Function.extend f g (fun _ => 0) (f (!s,j)) <
    Function.extend f g (fun _ => 0) (f (s,i))
  rw [inj.extend_apply,inj.extend_apply]
  have e : hop p (mate a L) (mate b R) (s,i.val+1) = (!s,j.val+1) := by
    refine Prod.ext rfl ?_
    cases s
    · exact (mirror_mate_iff hl i.isLt j.isLt).mpr arc
    · exact (mirror_mate_iff hr i.isLt j.isLt).mpr arc
  have hh := dec s (i.val+1) (mem_range.mpr (by omega)) (by omega)
  rw [e] at hh
  exact hh

/-- Exchanging the sides of a pair of largest supports preserves
compatibility, even though the component scan reflects only its second list. -/
theorem compatible_swap (hl : L ∈ supports p a b) (hr : R ∈ supports p b a) :
    compatible p (label L) (label R) ↔ compatible p (label R) (label L) :=
  ⟨fun h => compatible_of_escape hr hl (escape_of_compatible hl hr h).symm,
   fun h => compatible_of_escape hl hr (escape_of_compatible hr hl h).symm⟩

/-- The implication from circle complementarity to grid compatibility
holds with either cut, whenever the complementary count is satisfied. -/
theorem compatible_of_complementary {o : Bool} (hl : L ∈ supports p a b)
    (hr : R ∈ supports p b a)
    (hc : Complementary (range (p+1)) (opposite p o (gridBlocks b R)) (gridBlocks a L)) :
    compatible p (label L) (label R) :=
  compatible_of_escape hl hr (escape_of_complementary (grid_double hl) (grid_double hr) hc)

end SymFun.HookRibbon.Circle
