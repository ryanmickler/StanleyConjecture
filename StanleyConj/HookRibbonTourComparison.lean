import StanleyConj.HookRibbonTourNonminimal
import StanleyConj.HookRibbonConnectedCoupling

/-!
# Comparing the two forward words with a single joined word

The fixed-label argument in `bdd_circular_subwords.md` at `52e4bc7`,
§§3–5, uses two forward words. The proof of Theorem 7 of
`mixed_hook_tours.md` at `6a9e64d`, §6, reads the second word in
reverse, reversing the numbering of positions as well. We translate
the output and the minimum crossing bound, allowing the competing
words to have arbitrary letters.
-/

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv

variable {m n : ℕ} {L R : List (Fin m × Bool)}

/-- The second forward sweep is read in reverse order from the
join. Its two positions at each comparison are also reflected. -/
def backward (L : List (Fin m × Bool)) :=
  L.reverse.map fun a => (a.1.rev,a.2)

/-- Reflection and reversal undo themselves. -/
theorem backward_backward (L : List (Fin m × Bool)) : backward (backward L) = L := by
  simp [backward,List.map_reverse,Function.comp_def]

/-- The available comparisons in the reverse sweep are independent
of the choice of contacts. -/
theorem backward_map (L : List (Fin m × Bool)) :
    (backward L).map Prod.fst = (L.map Prod.fst).reverse.map Fin.rev := by
  simp [backward,List.map_reverse,Function.comp_def]

/-- The reverse sweep preserves the number of crossings. -/
theorem flags_backward (L : List (Fin m × Bool)) : flags (backward L) = flags L := by
  simp [backward,flags,Function.comp_def]

/-- Inverting the forward output and mirroring its positions gives
the output of the reverse sweep. -/
theorem out_backward (L : List (Fin m × Bool)) :
    out (backward L) = mirror (out L)⁻¹ := by
  have h (A : List (Fin m × Bool)) :
      out (A.map fun a => (a.1.rev,a.2)) = mirror (out A) := by
    induction A with
    | nil => ext; simp
    | cons a A ih =>
      obtain ⟨i,_|_⟩ := a <;> simp [step,ih,mirror_adj_mul]
  rw [backward,h,out_reverse]

/-- Read the pair of forward words as a single output on the first
input names. -/
def joinedOut (L R : List (Fin m × Bool)) := out L * out (backward R)

/-- Reflecting the inverse joined output gives the forward partner.
Consequently equality of joined outputs is exactly equality of all
partners. -/
theorem partner_joined (L R : List (Fin m × Bool)) :
    partner (out L) (out R) = Fin.revPerm * (joinedOut L R)⁻¹ := by
  rw [joinedOut,out_backward,mirror,partner]
  ext a : 1
  simp [Perm.inv_def]

/-- In comparing the two presentations it suffices to compare
the joined output permutations. -/
theorem joinedOut_iff {L' R' : List (Fin m × Bool)} :
    joinedOut L R = joinedOut L' R' ↔
    partner (out L) (out R) = partner (out L') (out R') := by
  rw [partner_joined,partner_joined,mul_left_cancel_iff,inv_inj]

/-- A list of comparisons skipped in full. These allow two
arbitrary pairs of words to be compared in common larger words. -/
def unused (L : List (Fin m × Bool)) := L.map fun a => (a.1,false)

/-- Skipping a word preserves its list of available letters. -/
theorem unused_map (L : List (Fin m × Bool)) :
    (unused L).map Prod.fst = L.map Prod.fst := by simp [unused,Function.comp_def]

/-- A skipped word contributes no crossings. -/
theorem flags_unused (L : List (Fin m × Bool)) : flags (unused L) = 0 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [unused,List.map_cons,flags_cons]
    change flags (unused L) + _ = 0
    simp [ih]

/-- A skipped word does not change the output permutation. -/
theorem out_unused (L : List (Fin m × Bool)) : out (unused L) = 1 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [unused,List.map_cons,out_cons]
    change _ * out (unused L) = 1
    simp [ih,step]

variable {J : JoinedWords n n} {p q : FlagPair n n}

/-- A solution for a pair of forward words minimizes total crossings
even against words with other available letters, provided the first
block and all partners are fixed. Append the second candidate to
each of the original words. On either candidate, skip all comparisons
belonging to the other one. -/
theorem minimum_against_arbitrary (hp : J.Solution p)
    (hq : HasBlocks (n+1) J.D (out q.1))
    (he : joinedOut q.1 q.2 = joinedOut p.1 p.2) :
    flags p.1 + flags p.2 ≤ flags q.1 + flags q.2 := by
  let K := { J with A := J.A ++ q.1.map Prod.fst, B := J.B ++ q.2.map Prod.fst }
  let r : FlagPair n n := (p.1 ++ unused q.1,p.2 ++ unused q.2)
  let s : FlagPair n n := (unused p.1 ++ q.1,unused p.2 ++ q.2)
  have h₁ : K.Solution r := by
    obtain ⟨u,v,a,b,⟨m₁,o₁,i₁⟩,m₂,o₂,i₂⟩ := hp
    refine ⟨u,v,a,b,⟨?_,?_,?_⟩,?_,?_,?_⟩
    · simp [K,r,unused_map,m₁]
    · simp only [r,out_append,out_unused,mul_one]
      exact o₁
    · simpa only [r,out_append,out_unused,mul_one,flags_append,flags_unused,Nat.add_zero] using i₁
    · simp [K,r,unused_map,m₂]
    · simp only [r,out_append,out_unused,mul_one]
      exact o₂
    · simpa only [r,out_append,out_unused,mul_one,flags_append,flags_unused,Nat.add_zero] using i₂
  have h₂ : K.Fits s := by
    apply h₁.fits.of_partner
    · simp [K,s,unused_map,hp.fits.1]
    · simp [K,s,unused_map,hp.fits.2.1]
    · simpa [K,s,out_unused] using hq
    · simpa [r,s,out_unused] using (joinedOut_iff.mp he).symm
  have le := (JoinedWords.solution_iff_minimum.mp h₁).2 s h₂
  simpa [r,s,flags_unused] using le

/-- **Minimum crossing bound in the joined convention.** Every
solution of the two forward words supplies the exact global lower
bound needed in `nonminimal_unique` for its own output and block
assignment. -/
theorem requiresCrossings_of_solution (hp : J.Solution p) :
    requiresCrossings (n+1) J.D 1 (joinedOut p.1 p.2) (flags p.1 + flags p.2) := by
  intro A B h e
  rw [one_mul] at h e
  have le := minimum_against_arbitrary (q := (A,backward B)) hp h (by
    simpa only [joinedOut,backward_backward] using e)
  simpa only [flags_backward] using le

end SymFun.HookRibbon.Words.TourHecke
