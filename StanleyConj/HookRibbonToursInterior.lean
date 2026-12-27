import StanleyConj.HookRibbonToursInteriorFixed
import StanleyConj.HookRibbonToursInteriorTours

/-!
# Interiority reduced to contacts of two nonfixed paths

This proves the fixed-path part of Theorem 3 in GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the circular
complex*, unpublished `mixed_hook_tours.md`, §§3–4 at `6a9e64d`.
The reduction has one hypothesis: a ridge whose deleted contact compares
two nonfixed paths lies in a second facet. It is proved as
`nonfixedShared_holds` in `HookRibbonToursInteriority`.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p a b : ℕ} {F G : Finset (Site p)} {x : Site p}

/-- The common two-line facet formula before specializing the rank sum. -/
def pairedFacets (p a b : ℕ) :=
  (((supports p a b) ×ˢ (supports p b a)).filter fun LR =>
    compatible p (label LR.1) (label LR.2)).image fun LR => LR.1.disjSum LR.2

/-- The two supports of each facet have the specified ranks in opposite order. -/
theorem paired_line (hf : F ∈ pairedFacets p a b) (s : Bool) :
    lineSupport F s ∈ supports p (if s then b else a) (if s then a else b) := by
  obtain ⟨⟨L,R⟩,hm,rfl⟩ := mem_image.mp hf
  obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hm).1
  rw [lineSupport_disjSum]
  cases s
  · exact hl
  · exact hr

/-- A same-label repair on either side extends to a second full facet
by leaving the other side unchanged. -/
theorem shared_of_lineRepair (hf : F ∈ pairedFacets p a b) (hx : x ∈ F)
    (h : LineRepair (if side x then b else a) (if side x then a else b) F x) :
    ∃ G ∈ pairedFacets p a b, G ≠ F ∧ F.erase x ⊆ G := by
  obtain ⟨⟨L,R⟩,hm,rfl⟩ := mem_image.mp hf
  obtain ⟨hm,hc⟩ := mem_filter.mp hm
  obtain ⟨hl,hr⟩ := mem_product.mp hm
  obtain ⟨T,ht,e,sub,miss⟩ := h
  rw [line_erase,lineSupport_disjSum] at sub
  rw [lineSupport_disjSum] at e
  cases x with
  | inl x =>
    change label T = label L at e
    change L.erase x ⊆ T at sub
    refine ⟨T.disjSum R,mem_image.mpr ⟨(T,R),mem_filter.mpr
      ⟨mem_product.mpr ⟨ht,hr⟩,?_⟩,rfl⟩,?_,?_⟩
    · simpa only [e] using hc
    · intro eq
      rw [← eq] at hx
      exact miss (by simpa [localSite] using hx)
    · intro y hy
      cases y with
      | inl y => simpa using sub (show y ∈ L.erase x by simpa using hy)
      | inr y => simpa using hy
  | inr x =>
    change label T = label R at e
    change R.erase x ⊆ T at sub
    refine ⟨L.disjSum T,mem_image.mpr ⟨(L,T),mem_filter.mpr
      ⟨mem_product.mpr ⟨hl,ht⟩,?_⟩,rfl⟩,?_,?_⟩
    · simpa only [e] using hc
    · intro eq
      rw [← eq] at hx
      exact miss (by simpa [localSite] using hx)
    · intro y hy
      cases y with
      | inl y => simpa using hy
      | inr y => simpa using sub (show y ∈ R.erase x by simpa using hy)

/-- Both paths at this comparison are physical or extra, so neither
is a fixed blank pair. -/
def NonfixedContact (a b : ℕ) (G : Finset (Site p)) (x : Site p) :=
  ∀ c, onLine p (if side x then b else a) (entry G x c)

/-- An unshared ridge containing the prescribed fixed-path contacts
can only arise by deleting a comparison of two nonfixed paths. -/
theorem nonfixed_of_unshared (hf : F ∈ pairedFacets p a b) (hg : G ∈ pairedFacets p a b)
    (hx : x ∈ G) (keep : KeepsPositive F (G.erase x) (side x) (if side x then b else a))
    (no : ¬ ∃ H ∈ pairedFacets p a b, H ≠ G ∧ G.erase x ⊆ H) :
    NonfixedContact a b G x := by
  have hl := onLine_of_no_repair (paired_line hf _) (paired_line hg _) hx keep
    (fun h => no (shared_of_lineRepair hg hx h))
  intro c
  have e : entry G x c = entry (G.erase x) x c := by
    unfold entry port
    rw [pos_before G x le_rfl]
  rw [e]
  cases c
  · exact hl.1
  · exact hl.2

/-- The nonfixed part of the ridge classification, used in §3 of
`mixed_hook_tours.md`. The residual version is the first assertion
of Lemma 3 in `residual_tour.md`, §3 at `8709e14`. The ordinary case is
proved as `nonfixedShared_holds`. -/
def NonfixedShared (p a b : ℕ) : Prop :=
  ∀ G ∈ pairedFacets p a b, ∀ x ∈ G, NonfixedContact a b G x →
    ∃ H ∈ pairedFacets p a b, H ≠ G ∧ G.erase x ⊆ H

/-- The fixed-path positive comparisons alone form an interior face
provided every nonfixed contact has another completion. -/
theorem interior_of_keeps {T : Finset (Site p)}
    (h : NonfixedShared p a b) (hf : F ∈ pairedFacets p a b)
    (keep : ∀ s, KeepsPositive F T s (if s then b else a)) :
    Interior (pairedFacets p a b) T := by
  intro G hg x hx sub
  by_contra no
  exact no (h G hg x hx (nonfixed_of_unshared hf hg hx
    (fun z hz hs hp => sub (keep _ z hz hs hp)) no))

/-- **Theorem 3 from the nonfixed ridge assertion.** The positive contacts
of every ordinary facet form an interior face. The theorem without the
hypothesis is `interiorContacts_holds`. -/
theorem interiorContacts_of_nonfixed (h : NonfixedShared (a+b+1) a b) :
    InteriorContacts a b := by
  intro F hf T keep
  exact interior_of_keeps h hf (ordinary_keeps hf keep)

end SymFun.HookRibbon.Circular.Tours
