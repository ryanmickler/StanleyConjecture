import StanleyConj.HookRibbonInitialInterval
import StanleyConj.HookRibbonInitialIncidence

/-!
# Moving all shared middle indices

Codex, `bdd_circular_heights.md` §2 (4) and `bdd_circular_chains.md` §2,
Lemma 3, at 52e4bc7. Keep the common slots in both determinants in their
original positions. Exchanging their assigned indices changes both
determinant signs and therefore preserves the product. This implements
the sign adjustment in the written proof before applying the inclusion
equations.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial Function

variable {p k l : ℕ}

/-- Index set of a list. -/
def indexSet (s : Fin k → Fin p) := univ.image s

/-- The intersection of the outgoing sources and incoming targets. -/
def shared (s : Fin k → Fin p) (v : Fin l → Fin p) := indexSet s ∩ indexSet v

/-- Indices available after the noncommon slots are kept fixed. -/
def available (s : Fin k → Fin p) (v : Fin l → Fin p) (W : Finset (Fin p)) :=
  W \ ((indexSet s ∪ indexSet v) \ shared s v)

/-- The interval violation implies the strict incidence bound, without
shortening either list. -/
theorem available_card_lt {s : Fin k → Fin p} {v : Fin l → Fin p}
    (hs : Injective s) (hv : Injective v) {W : Finset (Fin p)}
    (hsW : ∀ i, s i ∈ W) (hvW : ∀ j, v j ∈ W) (hc : W.card < k + l) :
    (available s v W).card < 2 * (shared s v).card := by
  have hu : indexSet s ∪ indexSet v ⊆ W :=
    union_subset (image_subset_iff.mpr fun i _ => hsW i) (image_subset_iff.mpr fun j _ => hvW j)
  have hi : shared s v ⊆ indexSet s ∪ indexSet v :=
    inter_subset_left.trans subset_union_left
  have he : (indexSet s ∪ indexSet v).card + (shared s v).card = k + l := by
    rw [shared, card_union_add_card_inter, indexSet, indexSet,
      card_image_of_injective _ hs, card_image_of_injective _ hv]
    simp
  have := card_le_card hu
  have := card_le_card hi
  rw [available, card_sdiff_of_subset (sdiff_subset.trans hu), card_sdiff_of_subset hi]
  omega

/-- Replace exactly the indices in `S`, leaving the other slots fixed. -/
def moveSlots (S : Finset (Fin p)) (x : Fin p → Fin p) (s : Fin k → Fin p) :=
  fun i => if s i ∈ S then x (s i) else s i

/-- Changing a single assigned index changes one slot of an injective list. -/
theorem moveSlots_update {s : Fin k → Fin p} (hs : Injective s) {S : Finset (Fin p)}
    {c : Fin p} (hc : c ∈ S) {i : Fin k} (hi : s i = c) (x : Fin p → Fin p) (a : Fin p) :
    moveSlots S (update x c a) s = update (moveSlots S x s) i a := by
  subst c
  funext z
  by_cases hz : z = i
  · simp [hz, moveSlots, hc]
  · simp [moveSlots, hz, hs.ne hz]

/-- Interchanging two assigned values is a permutation of two slots
in the full list. -/
theorem moveSlots_swap {s : Fin k → Fin p} (hs : Injective s) {S : Finset (Fin p)}
    {c d : Fin p} (hc : c ∈ S) (hd : d ∈ S) (hne : c ≠ d)
    {i j : Fin k} (hi : s i = c) (hj : s j = d) (x : Fin p → Fin p) (a b : Fin p) :
    moveSlots S (update (update x c a) d b) s =
      moveSlots S (update (update x c b) d a) s ∘ Equiv.swap i j := by
  have hij : i ≠ j := fun e => hne (hi.symm.trans ((congrArg s e).trans hj))
  simp only [moveSlots_update hs hd hj, moveSlots_update hs hc hi]
  funext z
  by_cases hzi : z = i
  · simp [hzi, hij]
  by_cases hzj : z = j
  · simp [hzj, hij]
  simp [Equiv.swap_apply_of_ne_of_ne hzi hzj, hzi, hzj]

/-- The unsorted product of minors, with assignment `x` in the common
middle slots. -/
def mixedProduct (pos t : Bool) (s r : Fin k → Fin p) (u v : Fin l → Fin p)
    (x : Fin p → Fin p) : MvPolynomial (NCoord p) ℂ :=
  rankMinor pos t (moveSlots (shared s v) x s) r *
    rankMinor pos (!t) u (moveSlots (shared s v) x v)

/-- Coincident assigned letters force a repeated column in the first
minor. -/
theorem mixedProduct_repeated (pos t : Bool) (s r : Fin k → Fin p) (u v : Fin l → Fin p)
    {c d : Fin p} (hc : c ∈ shared s v) (hd : d ∈ shared s v) (hne : c ≠ d)
    (x : Fin p → Fin p) (hx : x c = x d) : mixedProduct pos t s r u v x = 0 := by
  obtain ⟨i,_,hi⟩ := mem_image.mp (mem_inter.mp hc).1
  obtain ⟨j,_,hj⟩ := mem_image.mp (mem_inter.mp hd).1
  apply mul_eq_zero.mpr
  left
  by_contra hn
  have hij := (rankMinor_injective hn).1 (show moveSlots (shared s v) x s i =
      moveSlots (shared s v) x s j by simp [moveSlots, hi, hj, hc, hd, hx])
  exact hne (hi.symm.trans ((congrArg s hij).trans hj))

/-- The two signs cancel when two shared slots are exchanged. -/
theorem mixedProduct_swap (pos t : Bool) {s : Fin k → Fin p} (r : Fin k → Fin p)
    (u : Fin l → Fin p) {v : Fin l → Fin p} (hs : Injective s) (hv : Injective v)
    {c d : Fin p} (hc : c ∈ shared s v) (hd : d ∈ shared s v) (hne : c ≠ d)
    (x : Fin p → Fin p) (a b : Fin p) :
    mixedProduct pos t s r u v (update (update x c a) d b) =
    mixedProduct pos t s r u v (update (update x c b) d a) := by
  obtain ⟨i,_,hi⟩ := mem_image.mp (mem_inter.mp hc).1
  obtain ⟨j,_,hj⟩ := mem_image.mp (mem_inter.mp hd).1
  obtain ⟨m,_,hm⟩ := mem_image.mp (mem_inter.mp hc).2
  obtain ⟨n,_,hn⟩ := mem_image.mp (mem_inter.mp hd).2
  have hij : i ≠ j := fun e => hne (hi.symm.trans ((congrArg s e).trans hj))
  have hmn : m ≠ n := fun e => hne (hm.symm.trans ((congrArg v e).trans hn))
  have hA (y : Fin k → Fin p) : rankMinor pos t (y ∘ Equiv.swap i j) r =
      -rankMinor pos t y r := by
    unfold rankMinor
    exact (Matrix.det_permute' (Equiv.swap i j)
      (Matrix.of fun a b => (X (lineEntry pos t (y b) (r a)) : MvPolynomial (NCoord p) ℂ))).trans
        (by simp [Equiv.Perm.sign_swap hij])
  have hB (y : Fin l → Fin p) : rankMinor pos (!t) u (y ∘ Equiv.swap m n) =
      -rankMinor pos (!t) u y := by
    unfold rankMinor
    exact (Matrix.det_permute (Equiv.swap m n)
      (Matrix.of fun a b => (X (lineEntry pos (!t) (u b) (y a)) : MvPolynomial (NCoord p) ℂ))).trans
        (by simp [Equiv.Perm.sign_swap hmn])
  unfold mixedProduct
  rw [moveSlots_swap hs hc hd hne hi hj, moveSlots_swap hv hc hd hne hm hn,
    hA, hB, neg_mul_neg]

end SymFun.HookRibbon.Circular
