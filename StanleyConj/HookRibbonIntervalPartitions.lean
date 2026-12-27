import StanleyConj.HookRibbonShortestLine
import StanleyConj.HookRibbonCommonConnectivity

/-!
# The ordinary and residual Boolean interval partitions

This proves the shelling assertion of GPT Astra 6.3, *Integral mixed
differences for every hook by a shelling of the circular complex*, §§3
and 7, Theorem 8 (unpublished, `mixed_hook_tours.md` at `6a9e64d`), and
the interval theorem of *A Boolean interval partition of the residual
circular complex*, statement and §§2, 4–5 (unpublished,
`residual_tour.md` at `559f43b`).

Common complements give connectivity over each prescribed face.
The large-link sign tests complete the local criterion for the two
tour orders. We retain the actual lower endpoints when passing to
the Boolean partitions. At a residual end rank there is at most one
facet and its lower endpoint is empty.

The argument is outlined in `notes/hook_family/circular_complex.md`, §3.
-/

namespace SymFun.HookRibbon.Shelling

open Finset

variable {E : Type*} [DecidableEq E] {n : ℕ} {f : Fin n → Finset E}

/-- If the intervals starting at the restriction sets partition the
faces, the given order is a shelling. Indeed the first facet containing
a restriction set must already represent its interval. -/
theorem BooleanIntervals.isShelling (part : BooleanIntervals (restriction f) f) :
    IsShelling f := by
  intro k j hj sub
  obtain ⟨i,hi,first⟩ := wellFounded_lt.has_min
    {i : Fin n | restriction f k ⊆ f i} ⟨j,sub⟩
  have le : restriction f i ⊆ restriction f k := by
    intro x hx
    obtain ⟨_,l,lt,h⟩ := mem_filter.mp hx
    by_contra ne
    exact first l (fun _ hy => h (mem_erase.mpr ⟨fun e => ne (e ▸ hy),hi hy⟩)) lt
  have rep := part.2 (restriction f k) (mem_faces.mpr ⟨k,part.1 k⟩)
  have eq : i = k := rep.unique ⟨le,hi⟩ ⟨Subset.rfl,part.1 k⟩
  exact first j sub (eq.symm ▸ hj)

/-- When the lower end depends only on the facet, the unique interval
over a face also determines a unique facet, independently of indices. -/
theorem BooleanIntervals.unique_facet {D : Finset E → Finset E}
    {X : Finset (Finset E)} (part : BooleanIntervals (D ∘ f) f)
    (hf : univ.image f = X) {S : Finset E} (hs : ∃ F ∈ X, S ⊆ F) :
    ∃! F, F ∈ X ∧ D F ⊆ S ∧ S ⊆ F := by
  subst X
  obtain ⟨F,hF,sub⟩ := hs
  obtain ⟨i,_,rfl⟩ := mem_image.mp hF
  obtain ⟨k,hk,uniq⟩ := part.2 S (mem_faces.mpr ⟨i,sub⟩)
  refine ⟨f k, ⟨mem_image_of_mem f (mem_univ _),hk⟩, ?_⟩
  rintro G ⟨hG,h⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hG
  exact congrArg f (uniq j h)

end SymFun.HookRibbon.Shelling

namespace SymFun.HookRibbon.Circular.Tours.Machine

open Finset Shelling

/-- The local interval criterion gives a shelling in the same tour
order. The ridge rules identify the restriction sets with the negative
contacts, so uniqueness applies to the restriction sets themselves. -/
theorem tour_shelling {E Z : Type*} [DecidableEq E] {M : Machine E Z}
    {X : Finset (Finset E)} {d : ℕ} (pure : ∀ F ∈ X, F.card = d)
    (conn : ConnectedOverFaces X) (hc : ∀ F ∈ X, M.Complete F)
    (opp : M.Opposite X) (hi : M.PositiveInterior X) (hl : M.LargeLinkUnique X d) :
    ∃ (n : ℕ) (f : Fin n → Finset E), univ.image f = X ∧
      StrictMono (M.key ∘ f) ∧ IsShelling f ∧ BooleanIntervals (M.negativeSites ∘ f) f := by
  obtain ⟨n,f,hf,ho,part⟩ := intervals_of_local pure conn hc opp hi hl
  refine ⟨n,f,hf,ho,?_,part⟩
  have eq : restriction f = M.negativeSites ∘ f := by
    classical
    funext k
    ext x
    exact (restriction_iff hf ho pure opp hi k x).trans mem_filter.symm
  exact BooleanIntervals.isShelling (eq.symm ▸ part)

end SymFun.HookRibbon.Circular.Tours.Machine

namespace SymFun.HookRibbon.Circular

open Finset Shelling Tours

/-- **Theorem 8, shelling assertion.** In all ordinary ranks the
facets in increasing tour order give a shelling. The intervals from
their negative contacts to the facets partition the entire complex. -/
theorem circularTour_shelling (a b : ℕ) :
    ∃ (n : ℕ) (f : Fin n → Finset (Site (a+b+1))), univ.image f = circularFacets a b ∧
      StrictMono ((grid a b).key ∘ f) ∧ IsShelling f ∧
      BooleanIntervals ((grid a b).negativeSites ∘ f) f :=
  Machine.tour_shelling (fun _ h => card_facet h) (circularConnected_holds a b)
    (fun _ h => complete_of_facet h) (opposite_holds a b) (interiorContacts_holds a b)
    (largeLinkSigns_holds a b)

/-- The lower end prescribed by the residual interval theorem. It is
empty at either zero rank and consists of negative contacts otherwise. -/
noncomputable def residualLower (a b : ℕ) (F : Finset (Site (a+b))) : Finset (Site (a+b)) :=
  if a = 0 ∨ b = 0 then ∅ else (residualGrid a b).negativeSites F

/-- **Residual interval theorem.** In positive ranks the residual tour
order shells the complex with the negative contacts as lower ends.
At either zero rank the order condition is vacuous and the lower end
is empty. This includes the size zero convention in Lean. -/
theorem residualTour_shelling (a b : ℕ) :
    ∃ (n : ℕ) (f : Fin n → Finset (Site (a+b))), univ.image f = residualFacets a b ∧
      StrictMono ((residualGrid a b).key ∘ f) ∧ IsShelling f ∧
      BooleanIntervals (residualLower a b ∘ f) f := by
  by_cases hz : a = 0 ∨ b = 0
  · obtain ⟨n,f,hf,inj⟩ := exists_enumeration (residualFacets a b)
    have mem (i : Fin n) : f i ∈ residualFacets a b := hf ▸ mem_image_of_mem f (mem_univ i)
    have eq (i j : Fin n) : i = j :=
      inj ((residual_eq_allowed hz (mem i)).trans (residual_eq_allowed hz (mem j)).symm)
    have bot (i : Fin n) (S : Finset (Site (a+b))) : (residualLower a b ∘ f) i ⊆ S := by
      simp only [Function.comp_apply, residualLower, ite_eq_left hz]
      exact empty_subset _
    refine ⟨n,f,hf,fun i j h => (h.ne (eq i j)).elim,
      fun i j h => (h.ne (eq j i)).elim,fun i => bot i _,?_⟩
    intro S hs
    obtain ⟨k,hk⟩ := mem_faces.mp hs
    exact ⟨k,⟨bot k S,hk⟩,fun j _ => eq j k⟩
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have lower : residualLower a b = (residualGrid a b).negativeSites :=
    funext fun _ => ite_eq_right hz
  rw [lower]
  exact Machine.tour_shelling (fun _ h => residual_card h) (Residual.connectedOverFaces a b)
    (fun _ h => Residual.complete_of_facet ha hb h) (Residual.opposite_holds ha hb)
    (Residual.positiveInterior ha hb) (Residual.largeLinkUnique_holds a b)

/-- The ordinary shelling hypothesis holds for every pair of ranks. -/
theorem circularShelling_holds (a b : ℕ) : CircularShelling a b := by
  obtain ⟨n,f,hf,_,hs,_⟩ := circularTour_shelling a b
  exact ⟨n,f,hf,hs⟩

/-- The ordinary Boolean interval partition in the form used by the
character calculation, for every size `p = a+b+1`. -/
theorem circularIntervals_holds (a b : ℕ) : FacetIntervals (circularFacets a b) := by
  obtain ⟨n,f,hf,_,_,part⟩ := circularTour_shelling a b
  exact ⟨n,f,_,hf,part⟩

/-- The residual Boolean interval partition in the form used by the
character calculation, for every size `p = a+b`. -/
theorem residualIntervals_holds (a b : ℕ) : ResidualIntervals a b := by
  obtain ⟨n,f,hf,_,_,part⟩ := residualTour_shelling a b
  exact ⟨n,f,_,hf,part⟩

/-- For any ordinary face, exactly one facet contains the face and
has all its negative contacts in that face. This includes the empty
face whenever the facet family is nonempty. -/
theorem circular_unique_completion {a b : ℕ} {S : Finset (Site (a+b+1))}
    (hs : ∃ H ∈ circularFacets a b, S ⊆ H) :
    ∃! F, F ∈ circularFacets a b ∧ (grid a b).negativeSites F ⊆ S ∧ S ⊆ F := by
  obtain ⟨_,_,hf,_,_,part⟩ := circularTour_shelling a b
  exact part.unique_facet hf hs

/-- Every residual face belongs to exactly one interval with the
prescribed lower endpoint. No assumption on the two ranks is needed. -/
theorem residual_unique_completion {a b : ℕ} {S : Finset (Site (a+b))}
    (hs : ∃ H ∈ residualFacets a b, S ⊆ H) :
    ∃! F, F ∈ residualFacets a b ∧ residualLower a b F ⊆ S ∧ S ⊆ F := by
  obtain ⟨_,_,hf,_,_,part⟩ := residualTour_shelling a b
  exact part.unique_facet hf hs

end SymFun.HookRibbon.Circular
