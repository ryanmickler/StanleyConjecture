import StanleyConj.HookRibbonTourDescent
import StanleyConj.HookRibbonConnectedCompare

/-!
# A minimum-length test at the join

For the word reduction in `mixed_hook_tours.md` at `6a9e64d`, §6,
consider a reduced word on either side of a join. If the second
word interleaves two increasing blocks, all inversions at the cut
that disagree with the final order are forced by the prescribed
blocks. The correction term in `path_length_eq` therefore proves
minimality of the combined length.
-/

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv Finset

variable {m k : ℕ} {D : Set (Fin (m+1))} {u v : List (Fin m)}
  {ρ σ τ : Perm (Fin (m+1))}

/-- With no descent internal to the blocks, inverted names must
lie on different sides of the cut. -/
theorem inversion_crosses_cut
    (h : ∀ i : Fin m, i.val+1 ≠ k → ¬ descends σ i)
    {a b : Fin (m+1)} (hab : a < b) (rev : σ⁻¹ b < σ⁻¹ a) :
    a.val < k ∧ k ≤ b.val := by
  induction hb : b.val using Nat.strong_induction_on generalizing b with
  | h n ih =>
    have bn : 0 < n := by omega
    let i : Fin m := ⟨n-1,by omega⟩
    have e : i.succ = b := Fin.ext (by simp only [Fin.val_succ,i]; omega)
    by_cases hk : i.val+1 = k
    · have := congrArg Fin.val e
      rw [Fin.val_succ] at this
      omega
    have before : σ⁻¹ i.castSucc ≤ σ⁻¹ b := by
      rw [← e]
      exact le_of_not_gt (h i hk)
    have lt := before.trans_lt rev
    have da : a < i.castSucc := by
      have le : a ≤ i.castSucc := by simp only [Fin.le_def,Fin.val_castSucc,i]; omega
      exact le.lt_of_ne fun eq => lt.ne (congrArg (fun x => σ⁻¹ x) eq.symm)
    have step := ih (n-1) (by omega) da lt rfl
    change a.val < k ∧ k ≤ n-1 at step
    omega

/-- When the second part only interleaves the blocks, every inversion
disagreeing with the final order occurs at any other cut with the
same block assignment. -/
theorem forced_disagreement (ht : HasBlocks k D τ) (hr : HasBlocks k D ρ)
    (h : ∀ i : Fin m, i.val+1 ≠ k → ¬ descends σ i) :
    invSet τ⁻¹ \ invSet (τ * σ)⁻¹ ⊆ invSet ρ⁻¹ \ invSet (τ * σ)⁻¹ := by
  rintro ⟨a,b⟩ hmem
  obtain ⟨hin,hout⟩ := mem_sdiff.mp hmem
  obtain ⟨ab,t⟩ := mem_invSet.mp hin
  change a < b at ab
  change τ⁻¹ b < τ⁻¹ a at t
  have n : ¬ (τ * σ)⁻¹ b < (τ * σ)⁻¹ a := fun e => hout (mem_invSet.mpr ⟨ab,e⟩)
  have rev := (le_of_not_gt n).lt_of_ne (((τ * σ)⁻¹).injective.ne ab.ne)
  rw [mul_inv_rev,Perm.mul_apply,Perm.mul_apply] at rev
  obtain ⟨h₁,h₂⟩ := inversion_crosses_cut h t rev
  exact mem_sdiff.mpr ⟨mem_invSet.mpr ⟨ab,
    hr.lt ((ht.pos b).mp h₁) (fun e => (not_lt.mpr h₂) ((ht.pos a).mpr e))⟩,hout⟩

/-- The total inversion lengths of two words are the direct inversion
distance plus twice the number of disagreements at the join. -/
theorem joined_length (τ σ : Perm (Fin (m+1))) :
    inv τ + inv σ = inv (τ * σ) + 2 * (invSet τ⁻¹ \ invSet (τ * σ)⁻¹).card := by
  have h := path_length_eq (τ * σ) τ
  rwa [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,inv_inverse] at h

/-- Two reduced parts with no internal descent in the second part
have minimum total length among all words with the prescribed
blocks and the specified final output. -/
theorem minimum_of_interleaving (hu : IsReducedWord u) (hv : IsReducedWord v)
    (ht : HasBlocks k D (wordPerm u))
    (h : ∀ i : Fin m, i.val+1 ≠ k → ¬ descends (wordPerm v) i) :
    requiresCrossings k D 1 (wordPerm u * wordPerm v) (u.length + v.length) := by
  intro L R hl he
  rw [one_mul] at hl he
  have le := card_le_card (forced_disagreement ht hl h)
  have src := joined_length (wordPerm u) (wordPerm v)
  have dest := joined_length (out L) (out R)
  rw [he] at dest
  have l : inv (out L) ≤ flags L := by simpa using inv_mul_out_le 1 L
  have r : inv (out R) ≤ flags R := by simpa using inv_mul_out_le 1 R
  unfold IsReducedWord at hu hv
  omega

end SymFun.HookRibbon.Words.TourHecke
