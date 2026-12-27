import StanleyConj.HookRibbonConnectedMinimum

/-!
# Recovering the paired words from one pair of outputs

For GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*,
unpublished `bdd_circular_subwords.md` at `52e4bc7`, §§3–4, fix the memberships
and the partner of each input using any witness. We prove that the resulting
`JoinedWords.Fits` is exactly the condition on the two original permutations.
This calculation uses the equal sizes of the two halves of the square grid.
-/

namespace SymFun.HookRibbon.Words

open Equiv

variable {m n : ℕ}

/-- Reversing positions and letters commutes with composition. -/
theorem mirror_mul (x y : Perm (Fin (m + 1))) :
    mirror (x * y) = mirror x * mirror y := by
  ext z
  simp

/-- Mirroring the entire grid exchanges the two halves and mirrors each one. -/
theorem mirror_blockSum (x y : Perm (Fin (n + 1))) :
    mirror (m := n+1+n) (blockSum (r := n+1) (s := n+1) x y) = blockSum (mirror y) (mirror x) := by
  have l (i : Fin (n+1)) : (i.castAdd (n+1)).rev = i.rev.natAdd (n+1) := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have r (i : Fin (n+1)) : (i.natAdd (n+1)).rev = i.rev.castAdd (n+1) := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd]
    omega
  apply Equiv.Perm.ext
  intro z
  induction z using Fin.addCases (m := n+1) (n := n+1) with
  | left i => rw [mirror_apply, l, blockSum_right, r, blockSum_left, mirror_apply]
  | right i => rw [mirror_apply, r, blockSum_left, l, blockSum_right, mirror_apply]

/-- The input in the second grid meeting a given first input across complementary
positions at the join. -/
def partner (x y : Perm (Fin (m + 1))) := y * Fin.revPerm * x⁻¹

/-- The partner condition in forward exit coordinates. -/
theorem partner_iff (x y : Perm (Fin (m + 1))) (i j : Fin (m+1)) :
    partner x y i = j ↔ (x⁻¹ i).val + (y⁻¹ j).val + 1 = m+1 := by
  rw [partner, Perm.mul_apply, Perm.mul_apply, Fin.revPerm_apply, ← Perm.eq_inv_iff_eq,
    Fin.ext_iff, Fin.val_rev]
  omega

/-- The mirrored second output is obtained by applying the partner permutation
to the first output and reversing the resulting names. -/
theorem mirror_partner (x y : Perm (Fin (m + 1))) :
    mirror y = Fin.revPerm * partner x y * x := by
  rw [partner, mirror, mul_assoc Fin.revPerm _ x, inv_mul_cancel_right, mul_assoc]

namespace JoinedWords

variable {J : JoinedWords n n} {p q : FlagPair n n}

/-- The same relabelling converts every first output into the mirrored second
output. The two endpoint permutations are independent of the intermediate orders. -/
theorem mirror_secondOut (J : JoinedWords n n) (u v : Perm (Fin (n+1))) :
    mirror (J.secondOut u v) =
      (mirror J.τ * blockSum J.d⁻¹ (mirror J.e) * J.ρ⁻¹) * J.firstOut u v := by
  rw [secondOut, firstOut, mirror_mul, mirror_blockSum, mirror_mirror,
    mul_assoc _ J.ρ⁻¹, inv_mul_cancel_left, mul_assoc, blockSum_mul,
    ← mirror_mul, mul_inv_cancel_left]

/-- In a pair fitting the data, the first and second memberships agree with
their shuffles. -/
theorem Fits.blocks (hp : J.Fits p) :
    HasBlocks (n+1) J.D (out p.1) ∧ HasBlocks (n+1) J.E (out p.2) := by
  obtain ⟨_, _, u, v, ha, hb⟩ := hp
  rw [ha, hb]
  exact ⟨J.first.blocks.blockSum_mul _ _, J.second.blocks.blockSum_mul _ _⟩

/-- Every fitting pair induces the same partners on the input letters. -/
theorem Fits.partner_eq (hp : J.Fits p) (hq : J.Fits q) :
    partner (out p.1) (out p.2) = partner (out q.1) (out q.2) := by
  have aux : ∀ r, J.Fits r → Fin.revPerm * partner (out r.1) (out r.2) =
      mirror J.τ * blockSum J.d⁻¹ (mirror J.e) * J.ρ⁻¹ := by
    rintro r ⟨_, _, u, v, ha, hb⟩
    apply mul_right_cancel (b := out r.1)
    rw [← mirror_partner, hb, ha, mirror_secondOut]
  exact mul_left_cancel ((aux _ hp).trans (aux _ hq).symm)

/-- Conversely the first membership and the pairing to opposite positions
determine the required second output, including its membership and orientation. -/
theorem Fits.of_partner (hp : J.Fits p) (ha : q.1.map Prod.fst = J.A)
    (hb : q.2.map Prod.fst = J.B) (ht : HasBlocks (n+1) J.D (out q.1))
    (he : partner (out p.1) (out p.2) = partner (out q.1) (out q.2)) : J.Fits q := by
  have hr : ReducedAttains J.A (out q.1) := reducedAttains_iff.mpr ⟨_, ha, rfl⟩
  obtain ⟨ρ, U, V, hρ, hw⟩ := exists_block_words (reducedAttains_iff.mp hr) ht
  obtain ⟨u,w,_,_,h₁⟩ := (hw _).mp ⟨hr, ht⟩
  rw [hρ.unique J.first] at h₁
  let v := J.e * mirror w
  have eq : out q.1 = J.firstOut u v := by
    rw [firstOut, show v = J.e * mirror w from rfl, inv_mul_cancel_left, mirror_mirror, h₁]
  refine ⟨ha,hb,u,v,eq,?_⟩
  have h₂ : Fin.revPerm * partner (out p.1) (out p.2) =
      mirror J.τ * blockSum J.d⁻¹ (mirror J.e) * J.ρ⁻¹ := by
    obtain ⟨_,_,x,y,hx,hy⟩ := hp
    apply mul_right_cancel (b := out p.1)
    rw [← mirror_partner, hy, hx, mirror_secondOut]
  have h₃ : mirror (out q.2) = mirror (J.secondOut u v) := by
    rw [mirror_partner, ← he, h₂, eq, mirror_secondOut]
  simpa only [mirror_mirror] using congrArg mirror h₃

/-- Given the two lists of available swaps and one pair of flaggings, choose
the increasing shuffles and endpoint orders using that pair. No shortest-path
assumption on the pair is needed. -/
theorem exists_fitting (p : FlagPair n n) :
    ∃ J : JoinedWords n n, J.Fits p := by
  have split (L : List (Fin (n+1+n) × Bool)) :
      ∃ D ρ, ∃ u v : Perm (Fin (n+1)), IsShuffle (n+1) D ρ ∧ out L = ρ * blockSum u v := by
    let D : Set (Fin (n+1+n+1)) := {x | ((out L)⁻¹ x).val < n+1}
    have hd : HasBlocks (n+1) D (out L) := by intro x; simp [D]
    have hl : Attains (L.map Prod.fst) (out L) := ⟨_, rfl, rfl⟩
    obtain ⟨ρ,U,V,hρ,he⟩ := exists_block_words hl hd
    obtain ⟨u,v,_,_,ho⟩ := (he _).mp ⟨reducedAttains_iff.mpr hl, hd⟩
    exact ⟨D,ρ,u,v,hρ,ho⟩
  obtain ⟨D,ρ,u,w,hρ,h₁⟩ := split p.1
  obtain ⟨E,τ,v,z,hτ,h₂⟩ := split p.2
  refine ⟨⟨_,_,D,E,ρ,τ,hρ,hτ,u * (mirror z)⁻¹,v * (mirror w)⁻¹⟩, rfl,rfl,u,v,?_,?_⟩
  · simpa [firstOut, mul_inv_rev, mul_assoc] using h₁
  · simpa [secondOut, mul_inv_rev, mul_assoc] using h₂

end JoinedWords
end SymFun.HookRibbon.Words
