import StanleyConj.HookRibbonInitialLocalSeed
import StanleyConj.HookRibbonLineVariation

/-!
# The two triangular variations of a signed matching

Codex, *Exact prefix and circular counts*, §5 at `prefix_count.md` at
`6ea539c` (unpublished). The source and target in each label are in the
local rightward order. The second line uses reversed physical indices and
coefficient −1.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours

open Geo

variable {p : ℕ}

/-- Reading the signed representative in either local triangle gives
the signed indicator of its label, extended by zero to all positions. -/
theorem lineVariation_signedMatching (pos : Bool) (S T : Finset (LSite p)) (s t : ℕ) :
    lineVariation pos (signedMatching p (label S) (label T)) s t =
      if (s,t) ∈ label (if pos then S else T) then (if pos then (1 : ℂ) else -1) else 0 := by
  unfold lineVariation
  split
  · next h =>
    let c := decide (s % 2 = 1)
    let i : Fin p := ⟨s/2, by omega⟩
    let j : Fin p := ⟨t/2, by omega⟩
    have he : localArc c i j = (s,t) := by
      by_cases hs : s % 2 = 1 <;> simp [localArc,c,i,j,hs] <;> omega
    have hv : i.val + c.toNat ≤ j.val := by
      apply (vertexPos_lt_iff c i j).mp
      change (localArc c i j).1 < (localArc c i j).2
      rw [he]
      exact h.1
    have hz := localBlocks_seed pos (if pos then S else T)
      (fun _ => if pos then (1 : ℂˣ) else -1) c i j
    rw [localBlocks,Matrix.of_apply,he] at hz
    change signedMatching p (label S) (label T) (lineEntry pos c i j) = _
    rw [signedMatching,linePair,lineEntry_on pos c i j hv]
    cases pos <;> simpa using hz
  · next h =>
    rw [ite_eq_right]
    intro hm
    obtain ⟨hlt,hb,ho,_⟩ := (label_matching _).arc (s,t) hm
    exact h ⟨hlt,hb,ho⟩

/-- The first triangular variation is one exactly on the first label. -/
theorem lineVariation_signedMatching_true (S T : Finset (LSite p)) (s t : ℕ) :
    lineVariation true (signedMatching p (label S) (label T)) s t =
      if (s,t) ∈ label S then (1 : ℂ) else 0 :=
  lineVariation_signedMatching true S T s t

/-- The reflected triangular variation is minus one exactly on the second label. -/
theorem lineVariation_signedMatching_false (S T : Finset (LSite p)) (s t : ℕ) :
    lineVariation false (signedMatching p (label S) (label T)) s t =
      if (s,t) ∈ label T then (-1 : ℂ) else 0 :=
  lineVariation_signedMatching false S T s t

end SymFun.HookRibbon.Circular.Tours
