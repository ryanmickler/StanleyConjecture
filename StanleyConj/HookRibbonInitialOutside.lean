import StanleyConj.HookRibbonInitialSlots

/-!
# Leading-order comparison for simultaneous straightening

Codex, `bdd_circular_chains.md`, §2, Lemma 3, at 52e4bc7. Every common
middle slot may move. Signed length is still fixed. For a term entirely
on the chosen line a new common letter above the interval decides the
endpoint comparison even if all other letters have decreased.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Function
open scoped MonomialOrder

variable {p k l : ℕ}

/-- Sum a weight over a list before and after simultaneous replacement.
Each changed slot is counted exactly once when the original list is
injective. The new assignments need not be injective. -/
theorem sum_moveSlots {R : Type*} [AddCommMonoid R] {s : Fin k → Fin p} (hs : Injective s)
    {S : Finset (Fin p)} (hS : S ⊆ indexSet s) (x : Fin p → Fin p) (w : Fin p → R) :
    (∑ i, w (moveSlots S x s i)) + ∑ z ∈ S, w z =
      (∑ i, w (s i)) + ∑ z ∈ S, w (x z) := by
  let f := fun z => w (if z ∈ S then x z else z)
  have he : (∑ i, w (moveSlots S x s i)) = ∑ z ∈ indexSet s, f z := by
    rw [indexSet, sum_image hs.injOn]
    rfl
  have hd : (∑ z ∈ indexSet s \ S, f z) = ∑ z ∈ indexSet s \ S, w z :=
    sum_congr rfl fun z hz => by simp only [f, ite_eq_right (mem_sdiff.mp hz).2]
  have hi : (∑ z ∈ S, f z) = ∑ z ∈ S, w (x z) :=
    sum_congr rfl fun z hz => by simp only [f, ite_eq_left hz]
  have hsum : (∑ i, w (s i)) = ∑ z ∈ indexSet s, w z := (sum_image hs.injOn).symm
  rw [he, hsum, ← sum_sdiff hS, ← sum_sdiff hS (f := w), hi, hd]
  ac_rfl

/-- A permutation term in the product after the shared slots move. -/
def mixedExponent (pos t : Bool) (s r : Fin k → Fin p) (u v : Fin l → Fin p)
    (x : Fin p → Fin p) (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)) :=
  entryExponent pos t (moveSlots (shared s v) x s) (r ∘ σ) +
    entryExponent pos (!t) u (moveSlots (shared s v) x v ∘ τ)

/-- Total signed length is unchanged under every simultaneous assignment
and under arbitrary permutations in both determinant expansions. -/
theorem signedLength_mixedExponent (pos t : Bool) {s : Fin k → Fin p} (r : Fin k → Fin p)
    (u : Fin l → Fin p) {v : Fin l → Fin p} (hs : Injective s) (hv : Injective v)
    (x : Fin p → Fin p) (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)) :
    signedLength pos (mixedExponent pos t s r u v x σ τ) =
      signedLength pos (entryExponent pos t s r + entryExponent pos (!t) u v) := by
  rw [mixedExponent, map_add, map_add, entryExponent_signedLength, entryExponent_signedLength]
  have hs' := sum_moveSlots hs (S := shared s v) inter_subset_left x (fun z => 2 * (z.val : ℤ))
  have hv' := sum_moveSlots hv (S := shared s v) inter_subset_right x (fun z => 2 * (z.val : ℤ))
  simp only [signedLength, entryExponent, map_sum, Finsupp.weight_single, one_smul,
    signedStep_entry, sum_sub_distrib, sum_add_distrib]
  omega

/-- At any given index the endpoint count changes by twice the change
in its multiplicity in the common list. -/
theorem endpointCount_mixedExponent (pos t : Bool) {s : Fin k → Fin p} (r : Fin k → Fin p)
    (u : Fin l → Fin p) {v : Fin l → Fin p} (hs : Injective s) (hv : Injective v)
    (x : Fin p → Fin p) (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l))
    (h : OnLine pos (entryExponent pos t s r + entryExponent pos (!t) u v))
    (h' : OnLine pos (mixedExponent pos t s r u v x σ τ)) (j : Fin p) :
    endpointCount j (mixedExponent pos t s r u v x σ τ) +
        2 * (∑ z ∈ shared s v, if z = j then 1 else 0) =
      endpointCount j (entryExponent pos t s r + entryExponent pos (!t) u v) +
        2 * (∑ z ∈ shared s v, if x z = j then 1 else 0) := by
  simp only [mixedExponent, onLine_add, entryExponent_onLine_iff] at h h'
  rw [mixedExponent, map_add, map_add, entryExponent_endpointCount _ _ _ _ h'.1,
    entryExponent_endpointCount _ _ _ _ h'.2, entryExponent_endpointCount _ _ _ _ h.1,
    entryExponent_endpointCount _ _ _ _ h.2]
  let w := fun z : Fin p => if z = j then 1 else 0
  have hs' := sum_moveSlots hs (S := shared s v) inter_subset_left x w
  have hv' := sum_moveSlots hv (S := shared s v) inter_subset_right x w
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun z => w (r z)),
    Equiv.sum_comp τ (fun z => w (moveSlots (shared s v) x v z))]
  dsimp only [w] at *
  omega

/-- An outside assignment lowers every term of the product. An index
below the interval forces an edge off the line. Above the interval the
highest changed endpoint gains two counts. -/
theorem mixedExponent_outside_lt (m : MonomialOrder.{0,0} (NCoord p)) (pos t : Bool)
    {s : Fin k → Fin p} (r : Fin k → Fin p) (u : Fin l → Fin p) {v : Fin l → Fin p}
    (hs : Injective s) (hv : Injective v)
    {W : Finset (Fin p)} (hsW : ∀ i, s i ∈ W)
    {c : Fin p} (hc : c ∈ shared s v) {x : Fin p → Fin p} (hx : ∀ z ∈ shared s v, x z ∈ W)
    {q : Fin p} (hq : (∀ z ∈ W, z < q) ∨ ∀ w, q.val < (u w).val + (!t).toNat)
    (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l))
    (h : OnLine pos (entryExponent pos t s r + entryExponent pos (!t) u v)) :
    mixedExponent pos t s r u v (update x c q) σ τ ≺[chainOrderWith m]
      (entryExponent pos t s r + entryExponent pos (!t) u v) := by
  let d := mixedExponent pos t s r u v (update x c q) σ τ
  let e := entryExponent pos t s r + entryExponent pos (!t) u v
  have hd : d.degree = e.degree := by
    simp only [d, e, mixedExponent, map_add, entryExponent_degree]
  have hl : signedLength pos d = signedLength pos e :=
    signedLength_mixedExponent pos t r u hs hv _ σ τ
  by_cases h' : OnLine pos d
  · have hh : ∀ z ∈ W, z < q := by
      rcases hq with hq | hq
      · exact hq
      · obtain ⟨j,_,hj⟩ := mem_image.mp (mem_inter.mp hc).2
        have ht := (entryExponent_onLine_iff _ _ _ _).mp ((onLine_add _ _ _).mp h').2 (τ.symm j)
        simp only [Function.comp_apply, Equiv.apply_symm_apply, moveSlots, hj, ite_eq_left hc,
          update_self] at ht
        exact (not_lt_of_ge ht (hq _)).elim
    rw [(signedLength_eq_iff pos _).mpr h', (signedLength_eq_iff pos _).mpr h] at hl
    have hcnt := endpointCount_mixedExponent pos t r u hs hv (update x c q) σ τ h h'
    have changeAt (j : Fin p) (hj : q ≤ j) :
        endpointCount j d = endpointCount j e + 2 * (if q = j then 1 else 0) := by
      have hold : (∑ z ∈ shared s v, if z = j then 1 else 0) = 0 := by
        apply sum_eq_zero
        intro z hz
        obtain ⟨i,_,hi⟩ := mem_image.mp (mem_inter.mp hz).1
        exact ite_eq_right ((hh z (hi ▸ hsW i)).trans_le hj).ne
      have hnew : (∑ z ∈ shared s v, if update x c q z = j then 1 else 0) =
          (if q = j then 1 else 0) := by
        rw [sum_eq_single_of_mem c hc, update_self]
        intro z hz hne
        rw [update_of_ne hne, ite_eq_right ((hh _ (hx z hz)).trans_le hj).ne]
      simpa only [hold, hnew, mul_zero, add_zero] using hcnt j
    apply (chainOrderWith_lt_iff m _ _).mpr
    refine .inr ⟨hd, .inr ⟨by exact_mod_cast hl, .inl ⟨q, ?_, ?_⟩⟩⟩
    · intro j hj
      simpa only [ite_eq_right hj.ne, mul_zero, add_zero] using changeAt j hj.le
    · change endpointCount q e < endpointCount q d
      rw [changeAt q le_rfl, ite_eq_left rfl]
      exact Nat.lt_add_of_pos_right (by decide)
  · exact precedes_of_offLine m hd hl h' h

end SymFun.HookRibbon.Circular
