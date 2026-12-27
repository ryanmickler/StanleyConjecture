import StanleyConj.HookRibbonToursFrontier

/-!
# Exit lists and the mixed prefix inequality

We prove the list comparison of Codex's unpublished
`bdd_circular_ridges.md`, §2, equation (2) at `52e4bc7`. The lists here
are those of decreasing sort, even on smaller faces. All threshold
parameters count positions, starting at zero.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b s i j : ℕ} {S : Finset (LSite p)} {c : Bool}

/-- The permutation after sorting the entire square of one colour. -/
def exits (S : Finset (LSite p)) (c : Bool) := sorted S c (p*p)

/-- Increasing the input threshold removes one entry exactly when that
entry lies in the chosen prefix. -/
theorem countGE_drop (σ : Perm ℕ) (q n : ℕ) :
    countGE σ q n = countGE σ (q+1) n + if σ q < n then 1 else 0 := by
  have eq (x : ℕ) : (if q ≤ σ.symm x then 1 else 0 : ℕ) =
      (if q+1 ≤ σ.symm x then 1 else 0) + (if x = σ q then 1 else 0) := by
    have hx : x = σ q ↔ σ.symm x = q := σ.symm_apply_eq.symm
    split_ifs <;> omega
  unfold countGE
  simp_rw [eq]
  rw [sum_add_distrib]
  simp

/-- **The marked sources are precisely the right exits.** This holds
without assuming maximality or even the face inequalities. -/
theorem marked_iff_right (S : Finset (LSite p)) (c : Bool) (hi : i < p) :
    2*i+c.toNat ∈ marked S ↔ p ≤ exits S c (p+i) := by
  rw [marked_iff_drop _ _ hi]
  have h := top_count S c i (le_refl p)
  have h' := top_count S c (i+1) (le_refl p)
  rw [height_full,countGE_drop] at h
  rw [height_full,← Nat.add_assoc] at h'
  unfold exits
  split at h <;> omega

/-- The cardinality of the top exit prefix at source threshold `s`.
The complementary list counts sources at least `s` whose exit is in
the rightmost `i` positions, read in reverse. -/
def topGE (S : Finset (LSite p)) (c : Bool) (s i : ℕ) :=
  countGE (exits S c) (p+s) i

/-- The number of right exits in rows strictly below `j` whose sources
are at least `s`. -/
def rightGE (S : Finset (LSite p)) (c : Bool) (s j : ℕ) :=
  ∑ z ∈ Ico (2*p-j) (2*p), if p+s ≤ (exits S c).symm z then 1 else 0

/-- **Equation (5)** of Lemma 4 in `bdd_circular_chains.md`, §3 at
`52e4bc7`. The right exit count is the rectangular chain length. -/
theorem rightGE_eq (S : Finset (LSite p)) (c : Bool) (s : ℕ) (hj : j ≤ p) :
    rightGE S c s j = height S c s p j := by
  have tot := right_count S c s (Nat.zero_le p)
  rw [height_bottom,Nat.add_zero,Nat.sub_zero] at tot
  have e : countGE (exits S c) (p+s) (2*p-j) + rightGE S c s j = p-s := by
    unfold countGE rightGE
    rw [sum_range_add_sum_Ico _ (by omega)]
    exact tot
  exact Nat.add_left_cancel (e.trans (right_count S c s hj).symm)

/-- The total right exit count is exactly the attained rank. -/
theorem rightGE_full (S : Finset (LSite p)) (c : Bool) (s : ℕ) :
    rightGE S c s p = chainLenFrom S c s := by
  rw [rightGE_eq _ _ _ le_rfl,height_full]

/-- Every site of a chain ending below `i` has source strictly below
`i-c.toNat`, by the triangle of the given colour. -/
theorem height_target (S : Finset (LSite p)) (c : Bool) (s i : ℕ) :
    height S c s p i ≤ i-(s+c.toNat) := by
  obtain ⟨C,h,e⟩ := attain S c s p i
  rw [← e,Nat.add_comm s,Nat.sub_add_eq,← Nat.card_Ico]
  apply card_le_card_of_injOn (fun x => x.src.val)
  · intro x hx
    have ht : x.src.val + x.col.toNat ≤ x.tgt.val := x.2
    rw [h.chain.1 x hx] at ht
    have := h.row x hx
    exact mem_Ico.mpr ⟨h.lo x hx,by change x.src.val < i-c.toNat; omega⟩
  · exact fun x hx y hy he => h.chain.2.1 x hx y hy (Fin.ext he)

/-- The paired chain inequalities imply the mixed bound on every
interval. The incoming source starts one index earlier for the strict
triangle. -/
theorem mixed_interval (h : LineFace a b S) (c : Bool) (s i : ℕ) :
    height S c (s+(!c).toNat) i p + height S (!c) s p i ≤ i-(s+(!c).toNat) := by
  obtain ⟨C,l,e⟩ := attain S c (s+(!c).toNat) i p
  obtain ⟨D,r,f⟩ := attain S (!c) s p i
  by_cases hl : C.Nonempty
  · by_cases hr : D.Nonempty
    · by_contra! bad
      apply h.2.2 c C (mem_powerset.mpr l.sub) D (mem_powerset.mpr r.sub) l.chain r.chain hl hr
      intro u hu v hv
      have low : s+(!c).toNat ≤ u := by
        rcases mem_union.mp hu with hu | hu
        · obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
          exact l.lo x hx
        · obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
          have := r.lo x hx
          cases c <;> simp <;> omega
      have high : v < i := by
        rcases mem_union.mp hv with hv | hv <;> obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
        · exact l.col x hx
        · exact r.row x hx
      omega
    · rw [not_nonempty_iff_eq_empty.mp hr,card_empty] at f
      have := height_width S c (s+(!c).toNat) i p
      omega
  · rw [not_nonempty_iff_eq_empty.mp hl,card_empty] at e
    have := height_target S (!c) s i
    omega

/-- **Dominance of outgoing top exits over incoming right exits**,
equation (2) of `bdd_circular_ridges.md`, §2. This holds for every
line face and every pair of thresholds. -/
theorem mixed_counts (h : LineFace a b S) (c : Bool) (s : ℕ) (hi : i ≤ p) :
    rightGE S (!c) s i ≤ topGE S c (s+(!c).toNat) i := by
  rw [rightGE_eq _ _ _ hi]
  unfold topGE exits
  have := top_count S c (s+(!c).toNat) hi
  have := mixed_interval h c s i
  omega

end SymFun.HookRibbon.Circular.Tours
