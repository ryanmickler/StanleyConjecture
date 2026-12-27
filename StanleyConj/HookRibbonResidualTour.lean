import StanleyConj.HookRibbonBooleanIntervals
import StanleyConj.HookRibbonToursEnds
import StanleyConj.HookRibbonToursLinks
import StanleyConj.HookRibbonToursGrid

/-!
# The residual tour and the lower endpoints of its intervals

For positive ranks `a,b` and matrix size `p = a+b`, this is the tour of
`residual_tour.md` at `3424741`, §2. A physical position leads to the
opposite side. An extra blank ends on its own side by Lemma 2 of the
written proof. This changes the connection rule relative to the ordinary
tour.

The lower endpoint of a facet is its set of negative contacts. This
module deduces the interval partition from five hypotheses: the tour
visits every input once, the two completions of a ridge have opposite
signs, the positive contacts form an interior face, the facets over a
face are connected, and the sign test holds on large interior links. No
cycle test is needed on a link with at most four vertices. Later modules
prove all five, and the partition without hypotheses is
`residualIntervals_holds` in `HookRibbonIntervalPartitions`.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours

open Finset Shelling

namespace Machine

variable {E Z : Type*} [DecidableEq E] {M : Machine E Z}
  {X : Finset (Finset E)} {d : ℕ}

/-- The sites where the tour visits the later of the two positions first. -/
def negativeSites (M : Machine E Z) (F : Finset E) : Finset E := by
  classical
  exact F.filter (M.Negative F)

/-- Connectivity of the facets containing every prescribed face, via
exchanges of one site that preserve the face. -/
def ConnectedOverFaces (X : Finset (Finset E)) : Prop :=
  ∀ S F G, F ∈ X → G ∈ X → S ⊆ F → S ⊆ G →
    Relation.ReflTransGen (fun U V => U ∈ X ∧ V ∈ X ∧ U ≠ V ∧ S ⊆ U ∧ S ⊆ V ∧
      (U ∩ V).card + 1 = V.card) F G

/-- The local sign condition on large interior links. The two missing
sites of the completion must both have positive contacts. -/
def LargeLinkUnique (M : Machine E Z) (X : Finset (Finset E)) (d : ℕ) : Prop :=
  ∀ T : Finset E, T.card + 2 = d → Interior X T → 5 ≤ (vertices X T).card →
    ∀ F ∈ X, ∀ G ∈ X, M.PositiveOver T F → M.PositiveOver T G → F = G

/-- The ridge and link tests give the partition with the specified lower
endpoints. The proof first constructs the tour order, then identifies
its restriction sets and proves the local uniqueness needed for a shelling. -/
theorem intervals_of_local (pure : ∀ F ∈ X, F.card = d)
    (conn : ConnectedOverFaces X) (hc : ∀ F ∈ X, M.Complete F)
    (opp : M.Opposite X) (hi : M.PositiveInterior X) (hl : M.LargeLinkUnique X d) :
    ∃ (n : ℕ) (f : Fin n → Finset E), univ.image f = X ∧
      StrictMono (M.key ∘ f) ∧ BooleanIntervals (M.negativeSites ∘ f) f := by
  classical
  obtain ⟨n, f, hf, ho⟩ := M.exists_order hc
  have inj : Function.Injective f := fun _ _ e => ho.injective (congrArg M.key e)
  have mem (k : Fin n) : f k ∈ X := hf ▸ mem_image_of_mem f (mem_univ k)
  have hp (k : Fin n) := pure _ (mem k)
  have hr := restriction_iff hf ho pure opp hi
  have path (S : Finset E) (i j : Fin n) (si : S ⊆ f i) (sj : S ⊆ f j) :
      Relation.ReflTransGen (AdjOver f S) i j := by
    have lift : ∀ H, Relation.ReflTransGen (fun U V => U ∈ X ∧ V ∈ X ∧ U ≠ V ∧
        S ⊆ U ∧ S ⊆ V ∧ (U ∩ V).card + 1 = V.card) (f i) H →
        ∀ k, f k = H → Relation.ReflTransGen (AdjOver f S) i k := by
      intro H p
      induction p with
      | refl =>
        intro k e
        obtain rfl := inj e
        exact .refl
      | @tail H H' _ adj ih =>
        rintro k rfl
        obtain ⟨hH, -, ne, sub, sub', card⟩ := adj
        rw [← hf] at hH
        obtain ⟨l, -, rfl⟩ := mem_image.mp hH
        exact (ih l rfl).tail ⟨fun h => ne (congrArg f h), sub, sub', card⟩
    exact lift _ (conn S _ _ (mem i) (mem j) si sj) j rfl
  have hs : IsShelling f := by
    apply isShelling_of_local hp path
    intro T ht i j si sj
    by_cases hint : Interior X T
    · rcases le_or_gt 5 (vertices X T).card with large | small
      · exact inj (hl T ht hint large _ (mem i) _ (mem j)
          ((isSinkOver_iff hr i T).mp si) ((isSinkOver_iff hr j T).mp sj))
      · exact sinks_eq_of_small hf ho hp ht hint (by omega) si sj
    · exact sinks_eq_of_step_unique hp
        (step_unique_of_boundary hf inj pure opp hi hr ht hint)
        si sj (path T i j si.1 sj.1)
  have he : M.negativeSites ∘ f = restriction f := by
    funext k
    ext x
    simp only [Function.comp_apply, negativeSites, mem_filter, hr]
  exact ⟨n, f, hf, ho, he.symm ▸ hs.intervals⟩

end Machine

/-- The cyclic successor in the residual blank list. The first two blocks
have sizes `a,b`. The two extras occur in reverse side order, followed by
the last `b-1,a-1` blanks. This rule is used for positive ranks. -/
def residualNextBlank (a b : ℕ) (s : Bool) (i : ℕ) : Bool × ℕ :=
  let p := a+b
  if s then
    if i < b then (true,i+1)
    else if i = b then (false,a)
    else if i+1 < p then (true,i+1) else (false,0)
  else if i < a then
    if i+1 < a then (false,i+1) else (true,0)
  else if i+1 < p then (false,i+1)
  else if b+1 < p then (true,b+1) else (false,0)

/-- Physical exits change side. At a blank exit, including either extra,
use the successor on the list of blank starts for that same side. -/
def residualConnect (a b : ℕ) (s : Bool) (f : ℕ) : Bool × ℕ :=
  let p := a+b
  if f < p then (!s,p+f) else residualNextBlank a b s (f-p)

/-- The residual tour machine, with the second open path visited first.
The base point is the first blank of the first line for positive ranks. -/
def residualGrid (a b : ℕ) : Machine (Site (a+b)) State :=
  let p := a+b
  { start := startAt (false,0)
    input := input p
    exit := fun x c => (side x, time (localSite x) + 1,
      lower p (time (localSite x)) + c.toNat)
    forced := fun z =>
      if z.2.1 < length p then
        let k := lower p z.2.1
        (z.1, z.2.1+1, Equiv.swap k (k+1) z.2.2)
      else startAt (residualConnect a b z.1 z.2.2) }

/-- Every upper end of a residual interval has exactly `p²` sites. -/
theorem residual_card {a b : ℕ} {F : Finset (Site (a+b))} (hf : F ∈ residualFacets a b) :
    F.card = (a+b)^2 := by
  have h := (card_outside_residual hf).1
  rw [card_univ_sdiff, card_site, sq] at h
  rw [sq]
  have hu := card_le_univ F
  rw [card_site] at hu
  omega

/-- Under the local hypotheses of §§2–5 each face belongs to exactly one
interval with the negative contacts as its lower end. The hypotheses
involve the concrete residual grid and no shelling order is supplied.
`residualIntervals_holds` gives the partition without hypotheses. -/
theorem residualTour_intervals {a b : ℕ}
    (conn : Machine.ConnectedOverFaces (residualFacets a b))
    (hc : ∀ F ∈ residualFacets a b, (residualGrid a b).Complete F)
    (opp : (residualGrid a b).Opposite (residualFacets a b))
    (hi : (residualGrid a b).PositiveInterior (residualFacets a b))
    (hl : (residualGrid a b).LargeLinkUnique (residualFacets a b) ((a+b)^2)) :
    ∃ (n : ℕ) (f : Fin n → Finset (Site (a+b))), univ.image f = residualFacets a b ∧
      StrictMono ((residualGrid a b).key ∘ f) ∧
      BooleanIntervals ((residualGrid a b).negativeSites ∘ f) f :=
  Machine.intervals_of_local (fun _ h => residual_card h) conn hc opp hi hl



/-- At a zero rank every existing residual facet equals the entire allowed
set. The rank-zero line excludes one colour and each facet has `p²` sites. -/
theorem residual_eq_allowed {a b : ℕ} (hz : a = 0 ∨ b = 0)
    {F : Finset (Site (a+b))} (hf : F ∈ residualFacets a b) :
    F = univ.image (allowedLine a) := by
  apply eq_of_subset_of_card_le
  · obtain ⟨⟨L,R⟩,h,rfl⟩ := mem_image.mp hf
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp h).1
    rintro (x | x) hx
    · have hp := rank_pos_of_mem hl (x := x) (by simpa using hx)
      refine mem_image.mpr ⟨x, mem_univ _, ?_⟩
      cases hcol : x.col <;> simp [allowedLine, hcol] at hp ⊢ <;> omega
    · have hp := rank_pos_of_mem hr (x := x) (by simpa using hx)
      refine mem_image.mpr ⟨x, mem_univ _, ?_⟩
      cases hcol : x.col <;> simp [allowedLine, hcol] at hp ⊢ <;> omega
  · exact card_image_le.trans (by rw [card_univ, card_lsite, residual_card hf, sq])

/-- **Residual partition at either endpoint.** There is at most one
facet. Every face of the complex belongs to its interval with empty
lower endpoint. No tour hypotheses are used. -/
theorem residualIntervals_of_zero {a b : ℕ} (hz : a = 0 ∨ b = 0) :
    ResidualIntervals a b := by
  obtain ⟨n,f,hf,inj⟩ := exists_enumeration (residualFacets a b)
  have mem (i : Fin n) : f i ∈ residualFacets a b := hf ▸ mem_image_of_mem f (mem_univ i)
  refine ⟨n, f, fun _ => ∅, hf, fun _ => empty_subset _, ?_⟩
  intro S hs
  obtain ⟨k, hk⟩ := mem_faces.mp hs
  exact ⟨k, ⟨empty_subset _, hk⟩, fun j _ =>
    inj ((residual_eq_allowed hz (mem j)).trans (residual_eq_allowed hz (mem k)).symm)⟩

end SymFun.HookRibbon.Circular.Tours
