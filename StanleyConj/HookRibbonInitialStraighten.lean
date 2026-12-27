import StanleyConj.HookRibbonInitialSlots

/-!
# Straightening simultaneous middle assignments in a quotient

Codex, `bdd_circular_chains.md` §2, Lemma 3, at 52e4bc7. The inclusion
equations are imposed in a complex vector space quotient. The quotient
may discard terms outside the interval, provided it kills the scheme
fibre ideal and those outside terms. The size inequality forces the
original product to vanish in the quotient as well.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Function

variable {p k l a b : ℕ}

/-- In a shared slot, summing the product over every replacement is a
contraction in the fibre ideal, independent of the other assignments. -/
theorem mixedProduct_sum_mem (pos t : Bool)
    {s : Fin k → Fin (a+b+1)} (r : Fin k → Fin (a+b+1)) (u : Fin l → Fin (a+b+1))
    {v : Fin l → Fin (a+b+1)} (hs : Injective s) (hv : Injective v)
    {c : Fin (a+b+1)} (hc : c ∈ shared s v) (x : Fin (a+b+1) → Fin (a+b+1)) :
    (∑ q, mixedProduct pos t s r u v (update x c q)) ∈ Pivot.fibreIdeal a b := by
  obtain ⟨i,_,hi⟩ := mem_image.mp (mem_inter.mp hc).1
  obtain ⟨j,_,hj⟩ := mem_image.mp (mem_inter.mp hc).2
  simp only [mixedProduct, moveSlots_update hs hc hi, moveSlots_update hv hc hj]
  exact sum_rankMinor_mul_mem_fibre pos t _ r u _ i j

/-- A replacement colliding with an unchanged slot duplicates one
entry of that list. -/
theorem moveSlots_not_injective {s : Fin k → Fin p} {S : Finset (Fin p)}
    {c q : Fin p} (hc : c ∈ S) (hcs : c ∈ indexSet s)
    (hq : q ∉ S) (hqs : q ∈ indexSet s) (x : Fin p → Fin p) :
    ¬Injective (moveSlots S (update x c q) s) := by
  obtain ⟨i,_,hi⟩ := mem_image.mp hcs
  obtain ⟨j,_,hj⟩ := mem_image.mp hqs
  intro h
  have he : i = j := h (by simp [moveSlots, hi, hj, hq, hc])
  exact hq ((hi.symm.trans ((congrArg s he).trans hj)) ▸ hc)

/-- Only indices in the available set can contribute inside the
interval. Every other choice repeats a fixed column or row. -/
theorem mixedProduct_eq_zero_of_unavailable (pos t : Bool) (s r : Fin k → Fin p)
    (u v : Fin l → Fin p) {W : Finset (Fin p)} {c q : Fin p} (hc : c ∈ shared s v)
    (hq : q ∈ W) (hn : q ∉ available s v W) (x : Fin p → Fin p) :
    mixedProduct pos t s r u v (update x c q) = 0 := by
  have hh : q ∈ (indexSet s ∪ indexSet v) \ shared s v := by
    by_contra h
    exact hn (mem_sdiff.mpr ⟨hq,h⟩)
  obtain ⟨hr,hq'⟩ := mem_sdiff.mp hh
  by_contra he
  unfold mixedProduct at he
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp he
  rcases mem_union.mp hr with h | h
  · exact moveSlots_not_injective hc (mem_inter.mp hc).1 hq' h x (rankMinor_injective h₁).1
  · exact moveSlots_not_injective hc (mem_inter.mp hc).2 hq' h x (rankMinor_injective h₂).2

/-- **Mixed straightening before comparing monomials.** In any complex
subspace containing the fibre ideal, it suffices to include products
with one replacement outside the interval and all the other shared
slots assigned inside it. The conclusion includes every original
product whose two middle lists are too large for the interval. -/
theorem mixedProduct_mem_of_outside (pos t : Bool)
    {s : Fin k → Fin (a+b+1)} (r : Fin k → Fin (a+b+1)) (u : Fin l → Fin (a+b+1))
    {v : Fin l → Fin (a+b+1)} (hs : Injective s) (hv : Injective v)
    {W : Finset (Fin (a+b+1))} (hsW : ∀ i, s i ∈ W) (hvW : ∀ j, v j ∈ W)
    (hcard : W.card < k + l)
    (N : Submodule ℂ (MvPolynomial (NCoord (a+b+1)) ℂ))
    (hN : ∀ f ∈ Pivot.fibreIdeal a b, f ∈ N)
    (hout : ∀ c ∈ shared s v, ∀ x : Fin (a+b+1) → Fin (a+b+1),
      (∀ z ∈ shared s v, x z ∈ W) → ∀ q ∉ W, mixedProduct pos t s r u v (update x c q) ∈ N) :
    rankMinor pos t s r * rankMinor pos (!t) u v ∈ N := by
  let : IsAddTorsionFree ((MvPolynomial (NCoord (a+b+1)) ℂ) ⧸ N) :=
    IsAddTorsionFree.of_isTorsionFree ℂ _
  let F := fun x => N.mkQ (mixedProduct pos t s r u v x)
  have hz (f) : N.mkQ f = 0 ↔ f ∈ N := Submodule.Quotient.mk_eq_zero N
  have rel : InclusionRelations (shared s v) (available s v W) F := by
    constructor
    · intro c hc d hd hne x hx
      unfold F
      rw [mixedProduct_repeated pos t s r u v hc hd hne x hx, map_zero]
    · intro c hc d hd hne x e f
      exact congrArg N.mkQ (mixedProduct_swap pos t r u hs hv hc hd hne x e f)
    · intro c hc x hx
      have hall : ∑ q, F (update x c q) = 0 := by
        unfold F
        rw [← map_sum]
        exact (hz _).mpr (hN _ (mixedProduct_sum_mem pos t r u hs hv hc x))
      refine (sum_subset (subset_univ _) ?_).trans hall
      intro q _ hq
      apply (hz _).mpr
      by_cases h : q ∈ W
      · rw [mixedProduct_eq_zero_of_unavailable pos t s r u v hc h hq]
        exact N.zero_mem
      · exact hout c hc x (fun z hz => (mem_sdiff.mp (hx z hz)).1) q h
  have hid : ∀ c ∈ shared s v, id c ∈ available s v W := by
    intro c hc
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_inter.mp hc).1
    exact mem_sdiff.mpr ⟨hi ▸ hsW i, fun h => (mem_sdiff.mp h).2 hc⟩
  have he := rel.vanish (available_card_lt hs hv hsW hvW hcard) id hid
  have he' := (hz _).mp he
  have hid' {n : ℕ} (f : Fin n → Fin (a+b+1)) : moveSlots (shared s v) id f = f := by
    funext i
    simp [moveSlots]
  simpa only [mixedProduct, hid'] using he'

end SymFun.HookRibbon.Circular
