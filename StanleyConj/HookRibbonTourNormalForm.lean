import StanleyConj.HookRibbonTourReduction
import Mathlib.Order.Preorder.Finite

/-!
# The shortest joined words with fixed data are related by moves

In `mixed_hook_tours.md` at `6a9e64d`, §6, Theorem 7, a joined word
specifies a final order and a set of names before the cut. Move
internal descents from the second part to the first until the second
part only interleaves the two blocks. The resulting order at the join
is unique. This proves that any two shortest words for the same data
give the same positive counts, for arbitrary priorities.
-/

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv

variable {m k : ℕ} {D : Set (Fin (m+1))} {u v r s : List (Fin m)}
  {ρ σ θ δ : Perm (Fin (m+1))}

/-- A word of minimum total length for its output and its blocks
must use reduced words on both sides of the join. -/
theorem reduced_parts (h : HasBlocks k D (wordPerm u))
    (bound : requiresCrossings k D 1 (wordPerm u * wordPerm v) (u.length + v.length)) :
    IsReducedWord u ∧ IsReducedWord v := by
  obtain ⟨L,_,hl,rl⟩ := exists_reduced_clearing (u.map fun i => (i,true))
  obtain ⟨R,_,hr,rr⟩ := exists_reduced_clearing (v.map fun i => (i,true))
  change out L = wordPerm u at hl
  change out R = wordPerm v at hr
  have le := bound L R (by rwa [one_mul,hl]) (by rw [one_mul,hl,hr])
  rw [hl] at rl
  rw [hr] at rr
  have := (attains_wordPerm u).inv_le
  have := (attains_wordPerm v).inv_le
  unfold IsReducedWord
  omega

/-- Move every internal descent of the second word across the join.
Both parts remain reduced because the output, the halves and the
total length stay fixed. -/
theorem interleaving_form (h : HasBlocks k D (wordPerm u))
    (bound : requiresCrossings k D 1 (wordPerm u * wordPerm v) (u.length + v.length)) :
    ∃ a b, Moves k (u,v) (a,b) ∧ wordPerm a * wordPerm b = wordPerm u * wordPerm v ∧
      HasBlocks k D (wordPerm a) ∧ IsReducedWord a ∧ IsReducedWord b ∧
      ∀ i : Fin m, i.val+1 ≠ k → ¬ descends (wordPerm b) i := by
  induction hn : v.length using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    obtain ⟨l,r⟩ := reduced_parts h bound
    by_cases step' : ∃ i : Fin m, i.val+1 ≠ k ∧ descends (wordPerm v) i
    · obtain ⟨i,hi,hd⟩ := step'
      obtain ⟨w,e⟩ := front_of_descent r hd
      have left : wordPerm (u ++ [i]) = wordPerm u * adj i := by simp [wordPerm,step]
      have blocks : HasBlocks k D (wordPerm (u ++ [i])) := by
        rw [left,internal_blocks k D _ i hi]
        exact h
      have move : Moves k (u,v) (u ++ [i],w) :=
        (e.grids k [] u).2.trans (Moves.shift u w i hi).symm
      have len : (u ++ [i]).length + w.length = u.length + v.length := move.length_eq.symm
      have shorter : w.length < n := by
        have eq := e.data.1
        rw [List.length_cons] at eq
        omega
      have outEq : wordPerm (u ++ [i]) * wordPerm w = wordPerm u * wordPerm v := by
        rw [left,mul_assoc,← wordPerm_cons,← e.data.2]
      have bound' : requiresCrossings k D 1 (wordPerm (u ++ [i]) * wordPerm w)
          ((u ++ [i]).length + w.length) := by rwa [outEq,len]
      obtain ⟨a,b,mv,he,rest⟩ := ih w.length shorter blocks bound' rfl
      exact ⟨a,b,move.trans mv,he.trans outEq,rest⟩
    · exact ⟨u,v,.refl _,rfl,h,l,r,fun i hi hd => step' ⟨i,hi,hd⟩⟩

/-- The second part in interleaving form keeps the relative order
of any two positions in the same block. -/
theorem within_block (h : ∀ i : Fin m, i.val+1 ≠ k → ¬ descends σ i)
    {a b : Fin (m+1)} (lt : a < b) (same : a.val < k ↔ b.val < k) :
    σ⁻¹ a < σ⁻¹ b := by
  apply lt_of_le_of_ne _ ((σ⁻¹).injective.ne lt.ne)
  apply le_of_not_gt
  intro e
  have := inversion_crosses_cut h lt e
  omega

/-- **Uniqueness of the cut order.** Stable interleaving after the
join makes the labels in each block appear in their final order. -/
theorem interleaving_unique (hr : HasBlocks k D ρ) (hs : HasBlocks k D σ)
    (he : ρ * θ = σ * δ)
    (ht : ∀ i : Fin m, i.val+1 ≠ k → ¬ descends θ i)
    (hd : ∀ i : Fin m, i.val+1 ≠ k → ¬ descends δ i) : ρ = σ := by
  let f := σ⁻¹ * ρ
  have halves (a : Fin (m+1)) : (f a).val < k ↔ a.val < k :=
    (hs.pos (ρ a)).trans (hr a)
  have same (a : Fin (m+1)) : δ⁻¹ (f a) = θ⁻¹ a := by
    have eq : δ⁻¹ * f = θ⁻¹ := by
      unfold f
      rw [← mul_assoc,← mul_inv_rev,← he,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
    exact DFunLike.congr_fun eq a
  have strict : StrictMono f := by
    intro a b lt
    apply lt_of_le_of_ne _ (f.injective.ne lt.ne)
    apply le_of_not_gt
    intro bad
    have both : a.val < k ↔ b.val < k := by
      have := halves a
      have := halves b
      omega
    have rev := within_block hd bad ((halves b).trans (both.symm.trans (halves a).symm))
    rw [same,same] at rev
    exact (within_block ht lt both).not_gt rev
  have e : σ⁻¹ * ρ = 1 := by
    ext a : 1
    exact strict.apply_eq
  exact (inv_mul_eq_one.mp e).symm

/-- **Joined word equivalence at minimum length.** Every shortest
word with the specified halves and output can be used for computing
the count in any degree, by `Moves.card`. -/
theorem moves_of_minimum (hu : HasBlocks k D (wordPerm u)) (hr : HasBlocks k D (wordPerm r))
    (he : wordPerm u * wordPerm v = wordPerm r * wordPerm s)
    (hlen : u.length + v.length = r.length + s.length)
    (bound : requiresCrossings k D 1 (wordPerm u * wordPerm v) (u.length + v.length)) :
    Moves k (u,v) (r,s) := by
  obtain ⟨a,b,f,ef,ha,ra,rb,tb⟩ := interleaving_form hu bound
  rw [he,hlen] at bound
  obtain ⟨c,d,g,eg,hc,rc,rd,td⟩ := interleaving_form hr bound
  have outEq := ef.trans (he.trans eg.symm)
  have cut := interleaving_unique ha hc outEq tb td
  rw [cut] at outEq
  have l := rewrites_of_reduced ra rc cut
  have r' := rewrites_of_reduced rb rd (mul_left_cancel outEq)
  exact f.trans ((l.grids k [] b).1.trans ((r'.grids k [] c).2.trans g.symm))

end SymFun.HookRibbon.Words.TourHecke
