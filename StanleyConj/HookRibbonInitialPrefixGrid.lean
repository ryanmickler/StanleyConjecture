import StanleyConj.HookRibbonInitialPrefixHeight

/-!
# The strict-chain recurrence

Codex, `bdd_circular_heights.md` §4 (6), at 52e4bc7. Both square blocks
are indexed by source first. The two arguments of the first height
therefore occur in the opposite order from U.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset

variable {p i j k : ℕ} {t : Bool} {S : Finset (NCoord p)}

/-- Enlarging the rectangle can only increase its height. -/
theorem blockHeight_mono (t : Bool) (S : Finset (NCoord p)) {i' j' : ℕ}
    (hi : i ≤ i') (hj : j ≤ j') : blockHeight t S i j ≤ blockHeight t S i' j' := by
  apply BlockChain.le_height
  obtain ⟨s,r,hs,hr,hi',hj',he⟩ := blockHeight_chain t S i j
  exact ⟨s,r,hs,hr,fun z => (hi' z).trans_le hi,fun z => (hj' z).trans_le hj,he⟩

/-- The height is bounded by the shorter side, hence is zero on the axes. -/
theorem blockHeight_le_min (t : Bool) (S : Finset (NCoord p)) (i j : ℕ) :
    blockHeight t S i j ≤ min i j := by
  obtain ⟨s,r,hs,hr,hi,hj,_⟩ := blockHeight_chain t S i j
  have h {m n : ℕ} (f : Fin m → Fin p) (hf : StrictMono f)
      (hn : ∀ z, (f z).val < n) : m ≤ n := by
    let g : Fin m → Fin n := fun z => ⟨(f z).val,hn z⟩
    have hg : Function.Injective g :=
      fun _ _ he => hf.injective (Fin.ext (congrArg (@Fin.val n) he))
    simpa using Fintype.card_le_of_injective _ hg
  exact le_min (h _ hs hi) (h _ hr hj)

/-- Removing the last member of a nonempty chain decreases both
required side lengths by at least one. -/
theorem blockHeight_diag (t : Bool) (S : Finset (NCoord p)) (i j : ℕ) :
    blockHeight t S (i+1) (j+1) ≤ blockHeight t S i j + 1 := by
  generalize he : blockHeight t S (i+1) (j+1) = n
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    have h := blockHeight_chain t S (i+1) (j+1)
    rw [he] at h
    obtain ⟨s,r,hs,hr,hi,hj,hc⟩ := h
    apply Nat.succ_le_succ
    apply BlockChain.le_height
    exact ⟨s ∘ Fin.castSucc,r ∘ Fin.castSucc,hs.comp Fin.strictMono_castSucc,
      hr.comp Fin.strictMono_castSucc,
      fun z => Nat.lt_of_lt_of_le (hs (Fin.castSucc_lt_last z)) (Nat.le_of_lt_succ (hi (Fin.last k))),
      fun z => Nat.lt_of_lt_of_le (hr (Fin.castSucc_lt_last z)) (Nat.le_of_lt_succ (hj (Fin.last k))),
      fun z => hc _⟩

/-- Appending a larger index preserves strict increase. -/
theorem prefix_snoc_mono {s : Fin k → Fin p} (hs : StrictMono s)
    {x : Fin p} (hx : ∀ z, s z < x) :
    StrictMono (Fin.snoc (α := fun _ => Fin p) s x) := by
  intro z w h
  cases w using Fin.lastCases with
  | last =>
    cases z using Fin.lastCases with
    | last => exact (lt_irrefl _ h).elim
    | cast z => simpa using hx z
  | cast w =>
    cases z using Fin.lastCases with
    | last => exact ((Fin.le_last _).not_gt h).elim
    | cast z => simpa using hs (Fin.castSucc_lt_castSucc_iff.mp h)

/-- At an occupied cell, a longest chain in the previous diagonal
rectangle can be extended by the cell. -/
theorem blockHeight_of_mem {x y : Fin p} (h : lineEntry true t x y ∈ S) :
    blockHeight t S (x.val+1) (y.val+1) = blockHeight t S x.val y.val + 1 := by
  apply le_antisymm (blockHeight_diag _ _ _ _)
  apply BlockChain.le_height
  obtain ⟨s,r,hs,hr,hi,hj,hc⟩ := blockHeight_chain t S x.val y.val
  refine ⟨Fin.snoc s x, Fin.snoc r y, prefix_snoc_mono hs hi, prefix_snoc_mono hr hj,
    ?_,?_,?_⟩
  · intro z
    cases z using Fin.lastCases with
    | last => simp
    | cast z => simpa using Nat.lt_succ_of_lt (hi z)
  · intro z
    cases z using Fin.lastCases with
    | last => simp
    | cast z => simpa using Nat.lt_succ_of_lt (hj z)
  · intro z
    cases z using Fin.lastCases with
    | last => simpa using h
    | cast z => simpa using hc z

/-- The two smaller rectangles suffice if the final cell is absent. -/
theorem blockHeight_of_notMem {x y : Fin p} (h : lineEntry true t x y ∉ S) :
    blockHeight t S (x.val+1) (y.val+1) =
      max (blockHeight t S x.val (y.val+1)) (blockHeight t S (x.val+1) y.val) := by
  apply le_antisymm _ (max_le (blockHeight_mono _ _ (Nat.le_succ _) le_rfl)
    (blockHeight_mono _ _ le_rfl (Nat.le_succ _)))
  generalize he : blockHeight t S (x.val+1) (y.val+1) = n
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    have ha := blockHeight_chain t S (x.val+1) (y.val+1)
    rw [he] at ha
    obtain ⟨s,r,hs,hr,hi,hj,hc⟩ := ha
    rcases (Nat.le_of_lt_succ (hi (Fin.last k))).lt_or_eq with h₁ | h₁
    · apply le_max_of_le_left
      apply BlockChain.le_height
      exact ⟨s,r,hs,hr,fun z => (hs.monotone (Fin.le_last z)).trans_lt h₁,hj,hc⟩
    rcases (Nat.le_of_lt_succ (hj (Fin.last k))).lt_or_eq with h₂ | h₂
    · apply le_max_of_le_right
      apply BlockChain.le_height
      exact ⟨s,r,hs,hr,hi,fun z => (hr.monotone (Fin.le_last z)).trans_lt h₂,hc⟩
    exact (h (Fin.ext h₁ ▸ Fin.ext h₂ ▸ hc (Fin.last k))).elim

end SymFun.HookRibbon.Circular
