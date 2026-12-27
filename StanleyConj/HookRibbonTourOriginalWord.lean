import StanleyConj.HookRibbonTourLowestDegree

/-!
# Returning to a deletion of the original joined word

After exposing a double comparison, the shorter word need not be a
literal subword of the original grid. If it is shortest for its own
data, use degree one for that particular target. A single deletion of
the original word has the required data and is related to the shortened
word by moves. This is the first case in the argument in
`residual_intervals/progress.md` at `9732d44`, “Next step for the link
argument”, points 1 and 2.
-/

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv Finset

variable {m k : ℕ} {x y : Grids m} {D : Set (Fin (m+1))}

/-- The word of all crossings left after omitting the unflagged
comparisons. The order of the retained crossings is unchanged. -/
def crossings (L : List (Fin m × Bool)) := (L.filter Prod.snd).map Prod.fst

/-- Each flag contributes exactly one retained comparison. -/
theorem crossings_length (L : List (Fin m × Bool)) : (crossings L).length = flags L := by
  simp [crossings,flags,List.countP_eq_length_filter]

/-- Reading the retained crossings gives exactly the flagged output. -/
theorem crossings_out (L : List (Fin m × Bool)) : wordPerm (crossings L) = out L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨i,_|_⟩ := e <;> simp [crossings] at ih ⊢ <;> simp [step,ih]

/-- The names occurring in the first `k` positions of the state `σ`. -/
def firstBlock (k : ℕ) (σ : Perm (Fin (m+1))) : Set (Fin (m+1)) :=
  {a | (σ⁻¹ a).val < k}

/-- Every state satisfies the prescription of its own first block. -/
theorem hasFirstBlock (k : ℕ) (σ : Perm (Fin (m+1))) :
    HasBlocks k (firstBlock k σ) σ := by
  intro i
  simp [firstBlock,Perm.inv_def]

/-- A word obtained by omitting one comparison on either side of the
join. The flags specify the occurrence even if a letter is repeated. -/
def SingleDeletion (x y : Grids m) : Prop :=
  ∃ L R : List (Fin m × Bool), L.map Prod.fst = x.1 ∧ R.map Prod.fst = x.2 ∧
    flags L + flags R + 1 = x.1.length + x.2.length ∧ y = (crossings L,crossings R)

/-- If the word after replacing a double comparison by a single one
is shortest, the original word has exactly one positive deletion
giving these data, for any choice of visit priorities. -/
theorem Exposes.unique_deletion (e : Exposes k x y) (h : HasBlocks k D (wordPerm y.1))
    (bound : requiresCrossings k D 1 (wordPerm y.1 * wordPerm y.2)
      (y.1.length + y.2.length)) (π : Fin (m+1) ↪ ℕ) :
    (joinedChoices π k D 1 (wordPerm y.1 * wordPerm y.2) x.1 x.2 1).card = 1 := by
  have len := e.length_eq
  rw [e.single (by rw [← len,Nat.add_sub_cancel]; exact bound),zero_count]
  simp [h]

/-- **Return to the original grid.** The shortened word is move
equivalent to a single deletion of the original word whenever it
has minimum length. The same deletion can be used for all targets,
even when targets prescribe different priority orders. -/
theorem Exposes.original_deletion (e : Exposes k x y) (h : HasBlocks k D (wordPerm y.1))
    (bound : requiresCrossings k D 1 (wordPerm y.1 * wordPerm y.2)
      (y.1.length + y.2.length)) :
    ∃ z, SingleDeletion x z ∧ Moves k y z := by
  classical
  let π : Fin (m+1) ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  obtain ⟨⟨L,R⟩,hLR⟩ := card_pos.mp (lt_of_lt_of_eq Nat.zero_lt_one (e.unique_deletion h bound π).symm)
  obtain ⟨hp,hb,he,hs⟩ := mem_filter.mp hLR
  obtain ⟨hL,hR⟩ := mem_sigma.mp hp
  have h₁ : L.map Prod.fst = x.1 := positive_word π x.1 1 hL
  have h₂ : R.map Prod.fst = x.2 := positive_word π x.2 (1 * out L) hR
  change HasBlocks k D (1 * out L) at hb
  change 1 * out L * out R = wordPerm y.1 * wordPerm y.2 at he
  rw [one_mul] at hb he
  have len := e.length_eq
  have le₁ : flags L ≤ x.1.length := by rw [← h₁,List.length_map]; exact List.countP_le_length
  have le₂ : flags R ≤ x.2.length := by rw [← h₂,List.length_map]; exact List.countP_le_length
  have count : flags L + flags R + 1 = x.1.length + x.2.length := by
    change x.1.length - flags L + (x.2.length - flags R) = 1 at hs
    omega
  refine ⟨_,⟨L,R,h₁,h₂,count,rfl⟩,moves_of_minimum h ?_ ?_ ?_ bound⟩
  · rwa [crossings_out]
  · rwa [crossings_out,crossings_out,eq_comm]
  · rw [crossings_length,crossings_length]
    omega

end SymFun.HookRibbon.Words.TourHecke
