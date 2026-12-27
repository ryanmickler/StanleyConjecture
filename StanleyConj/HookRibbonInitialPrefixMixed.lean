import StanleyConj.HookRibbonInitialPrefixOrder
import StanleyConj.HookRibbonInitialMixed

/-!
# Straightening the row and column prefixes

Codex, `bdd_circular_heights.md` §2 (4), at 52e4bc7. The first list of
sources and second list of targets are both row indices of U and V when
the first minor is in B. They are both column indices when the first
minor is in A. This uses V = Bᵀ. The two determinants keep their
original slots as in `HookRibbonInitialSlots`, so the paired permutation
signs cancel in every contraction.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Function
open scoped MonomialOrder

variable {a b p k l : ℕ}

/-- A list inside the prefix has zero multiplicity at or above any
position beyond the prefix. -/
theorem no_index_above {s : Fin k → Fin p} {j : Fin p} (h : ∀ i, s i < j) :
    (∑ i, if s i = j then 1 else 0) = 0 :=
  sum_eq_zero fun i _ => ite_eq_right (h i).ne

/-- When one shared slot is replaced by the outside value `q`,
all entries of each moved list are at most `q`. -/
theorem moveSlots_le_outside {s : Fin k → Fin p} {S : Finset (Fin p)} {c q : Fin p}
    {x : Fin p → Fin p} (hs : ∀ i, s i < q) (hx : ∀ z ∈ S, x z < q) (i : Fin k) :
    moveSlots S (update x c q) s i ≤ q := by
  by_cases hi : s i ∈ S
  · rw [moveSlots, ite_eq_left hi]
    by_cases he : s i = c
    · rw [he,update_self]
    · rw [update_of_ne he]
      exact (hx _ hi).le
  · rw [moveSlots, ite_eq_right hi]
    exact (hs i).le

/-- The largest changed index in any outside product gains
multiplicity. All other shared slots may have changed at the same
time. Arbitrary determinant permutations preserve the comparison. -/
theorem prefix_outside_lt (m : MonomialOrder.{0,0} (NCoord p)) (t : Bool)
    (s r : Fin k → Fin p) (u v : Fin l → Fin p) {c : Fin p} (hc : c ∈ shared s v)
    {x : Fin p → Fin p} {q : Fin p} (hs : ∀ i, s i < q) (hv : ∀ j, v j < q)
    (hx : ∀ z ∈ shared s v, x z < q)
    (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)) :
    mixedExponent true t s r u v (update x c q) σ τ ≺[prefixOrderWith m]
      (entryExponent true t s r + entryExponent true (!t) u v) := by
  let s' := moveSlots (shared s v) (update x c q) s
  let v' := moveSlots (shared s v) (update x c q) v
  have hs' (i) : s' i ≤ q := moveSlots_le_outside hs hx i
  have hv' (i) : v' i ≤ q := moveSlots_le_outside hv hx i
  have he (j : Fin p) :
      squareCount j (mixedExponent true t s r u v (update x c q) σ τ) =
      ((∑ i, if s' i = j then 1 else 0) + ∑ i, if r i = j then 1 else 0) +
      ((∑ i, if u i = j then 1 else 0) + ∑ i, if v' i = j then 1 else 0) := by
    rw [mixedExponent,map_add,entryExponent_squareCount,entryExponent_squareCount]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i => if r i = j then (1 : ℕ) else 0),
      Equiv.sum_comp τ (fun i => if v' i = j then (1 : ℕ) else 0)]
  apply (prefixOrderWith_lt_iff m _ _).mpr
  refine .inr ⟨by simp only [mixedExponent,map_add,entryExponent_degree],.inl ⟨q,?_,?_⟩⟩
  · intro j hj
    rw [he,map_add,entryExponent_squareCount,entryExponent_squareCount,
      no_index_above (fun i => (hs' i).trans_lt hj), no_index_above (fun i => (hv' i).trans_lt hj),
      no_index_above (fun i => (hs i).trans hj),no_index_above (fun i => (hv i).trans hj)]
  · rw [he,map_add,entryExponent_squareCount,entryExponent_squareCount,no_index_above hs,
      no_index_above hv]
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_inter.mp hc).1
    have hi' : s' i = q := by simp [s',moveSlots,hi,hc]
    have hpos : 0 < ∑ j, if s' j = q then 1 else 0 :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_univ _,by simp [hi']⟩
    omega


/-- Prefix straightening in both orientations. The first list of
sources and the second list of targets belong to the first `n`
indices. If the combined length exceeds `n`, their diagonal product
leads a monic relation in the scheme fibre. The proof allows any
excess and any overlap. -/
theorem prefix_mixed_initial_fibre (m : MonomialOrder.{0,0} (NCoord (a+b+1)))
    (t : Bool) {s r : Fin k → Fin (a+b+1)} {u v : Fin l → Fin (a+b+1)}
    (hs : StrictMono s) (hr : StrictMono r) (hu : StrictMono u) (hv : StrictMono v)
    {n : ℕ} (hsn : ∀ i, (s i).val < n) (hvn : ∀ j, (v j).val < n) (hc : n < k+l) :
    ∃ f ∈ Pivot.fibreIdeal a b, (prefixOrderWith m).Monic f ∧
      (prefixOrderWith m).degree f = entryExponent true t s r + entryExponent true (!t) u v := by
  let W := univ.filter (fun i : Fin (a+b+1) => i.val < n)
  have hb : W.image Fin.val ⊆ range n := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (mem_filter.mp hj).2
  have hW := card_le_card hb
  rw [card_image_of_injective _ Fin.val_injective,card_range] at hW
  refine mixed_initial_of_lt (prefixOrderWith m) true t hs.injective hv.injective
    (prefixMinor_diagonal m t hs hr) (prefixMinor_diagonal m (!t) hu hv)
    (fun i => mem_filter.mpr ⟨mem_univ _,hsn i⟩) (fun i => mem_filter.mpr ⟨mem_univ _,hvn i⟩)
    (hW.trans_lt hc) ?_
  intro c hcs x hx q hq σ τ
  have hn : n ≤ q.val := le_of_not_gt fun h => hq (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact prefix_outside_lt m t s r u v hcs (fun i => (hsn i).trans_le hn)
    (fun i => (hvn i).trans_le hn) (fun z hz => ((mem_filter.mp (hx z hz)).2).trans_le hn) σ τ

end SymFun.HookRibbon.Circular
