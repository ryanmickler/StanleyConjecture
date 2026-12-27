import StanleyConj.HookRibbonInitialLocalClosure

/-!
# Specializing matching coefficients

Codex, `bdd_circular_facets.md` §3, Lemma 4 at 52e4bc7 (unpublished). We
identify all local pivots, including on the reversed line, and allow
arbitrary zero entries by a simultaneous specialization.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix MvPolynomial

variable {p : ℕ} {S : Finset (LSite p)} {M : LineBlocks p}

/-- All entries of both full squares, in source and target order. -/
abbrev LocalSlot (p : ℕ) := Bool × Fin p × Fin p

/-- Arc weights are read from the physically ordered edge. -/
def slotEdge (pos : Bool) (e : LocalSlot p) : ℕ × ℕ :=
  if pos then localArc e.1 e.2.1 e.2.2 else localArc e.1 e.2.2.rev e.2.1.rev

/-- Distinct entries give distinct pairs even on the reversed line. -/
theorem slotEdge_injective (pos : Bool) :
    Function.Injective (slotEdge (p := p) pos) := by
  rintro ⟨t,i,j⟩ ⟨u,k,l⟩ h
  cases pos <;> cases t <;> cases u <;>
    simp [slotEdge,localArc,Fin.val_rev,Fin.ext_iff] at h ⊢ <;> omega

/-- A label entry starts at a mark and ends at a later nonmark. -/
theorem stackAllowed_of_label {t : Bool} {i j : Fin p}
    (h : localArc t i j ∈ label S) : StackAllowed S t i j := by
  obtain ⟨hlt,_,_,ha,hb⟩ := (Tours.label_matching S).arc _ h
  simp only [localArc] at ha hb hlt
  exact ⟨of_decide_eq_true ha,of_decide_eq_false hb,by cases t <;> simp at hlt ⊢ <;> omega⟩

/-- The edge in the second list has its two endpoints reflected and
swapped. -/
theorem slotEdge_mem (pos t : Bool) (i j : Fin p) :
    slotEdge pos (t,i,j) ∈ (if pos then label S else reflectedEdges p (label S)) ↔
      localArc t i j ∈ label S := by
  cases pos
  · simp only [Bool.false_eq_true,↓reduceIte,reflectedEdges,List.mem_map]
    constructor
    · rintro ⟨⟨x,y⟩,hm,he⟩
      obtain ⟨hlt,hb,_⟩ := (Tours.label_matching S).arc _ hm
      have hh : localArc t i j = (x,y) := by
        cases t <;> simp [slotEdge,localArc,Fin.val_rev] at he hlt hb ⊢ <;> omega
      rwa [hh]
    · intro h
      refine ⟨_,h,?_⟩
      cases t <;> simp [slotEdge,localArc,Fin.val_rev] <;> omega
  · rfl

/-- Entrywise identification of the two matching seeds in local coordinates. -/
theorem localBlocks_seed (pos : Bool) (S : Finset (LSite p)) (u : ℕ × ℕ → ℂˣ)
    (t : Bool) (i j : Fin p) :
    localBlocks pos (lineSeed pos (label S) u) t j i =
      if localArc t i j ∈ label S then (u (slotEdge pos (t,i,j)) : ℂ) else 0 := by
  rw [localBlocks,Matrix.of_apply,lineSeed]
  by_cases he : sitePos (coordSite (lineEntry pos t i j)) = pos
  · have ha : arrowEdge (lineEntry pos t i j) = slotEdge pos (t,i,j) := by
      rw [arrowEdge,he]
      cases pos <;> cases t <;> simp [slotEdge,localArc,arrowEnds,lineEntry]
    simp only [he,ha,slotEdge_mem,true_and]
  · have hn : localArc t i j ∉ label S :=
      fun h => he (lineEntry_on _ _ _ _ (stackAllowed_of_label h).2.2)
    simp [he,hn]

/-- A matrix with support exactly the label lies in its orbit. -/
theorem inMatching_of_pivots (pos : Bool)
    (hm : ∀ t i j, M t j i ≠ 0 ↔ localArc t i j ∈ label S) :
    InMatching pos (label S) M := by
  let v (e : LocalSlot p) : ℂˣ :=
    if h : M e.1 e.2.2 e.2.1 ≠ 0 then Units.mk0 _ h else 1
  let u := Function.extend (slotEdge pos) v (fun _ => 1)
  let x := lineSeed (p := p) pos (label S) u
  have hx : x ∈ matchingOrbit p pos (label S) := ⟨u,.base⟩
  refine ⟨x,mem_zeroLocus_iff.mpr (fun _ hf => mem_vanishingIdeal_iff.mp hf _ hx),?_⟩
  ext t j i
  unfold x u
  rw [localBlocks_seed,(slotEdge_injective pos).extend_apply]
  by_cases he : localArc t i j ∈ label S
  · simp [he,v,(hm t i j).mpr he]
  · simp [he,not_not.mp (mt (hm t i j).mp he)]

/-- The closure contains all matrices supported on any subset of
the original matching. This includes the zero matrix. -/
theorem inMatching_of_subset (pos : Bool)
    (hm : ∀ t i j, M t j i ≠ 0 → localArc t i j ∈ label S) :
    InMatching pos (label S) M := by
  let N : LineBlocks p := fun t => Matrix.of fun j i =>
    if localArc t i j ∈ label S ∧ M t j i = 0 then 1 else 0
  apply InMatching.affine (N := N)
  intro z hz
  apply inMatching_of_pivots
  intro t i j
  by_cases he : M t j i = 0
  · by_cases h : localArc t i j ∈ label S <;> simp [N,he,h,hz]
  · simp [N,he,hm t i j he]

end SymFun.HookRibbon.Circular
