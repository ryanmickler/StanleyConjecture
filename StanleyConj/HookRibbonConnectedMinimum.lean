import StanleyConj.HookRibbonConnectedJoined

/-!
# Minimum total flag count for two prescribed exit lists

A variant of the length argument of GPT Astra 6.3,
*Connectivity for a fixed matching in the hook degeneration*, unpublished,
`bdd_circular_subwords.md` at `52e4bc7`, §§3–5. If a pair of words realizes
the prescribed halves and paired inputs, it admits a shortest realization
even with prescribed steps omitted. Equality of flag counts with a shortest
realization forces both shortest-path conditions and both reducedness tests.
This lets the grid size bound replace a separate calculation of the
minimum for each matching.
-/

namespace SymFun.HookRibbon.Words

variable {m r s : ℕ}

/-- If the two words can meet at any common order, they can meet along a shortest
path. Reduce the full concatenation, allowing its cut order to change. -/
theorem exists_middle_of_meet {U V : List (Fin m)} {d u : Equiv.Perm (Fin (m + 1))}
    (hU : Attains U u) (hV : Attains V (d⁻¹ * u)) : ∃ v, Middle U V d v := by
  obtain ⟨A, ha, hu⟩ := hU
  obtain ⟨B, hb, hv⟩ := hV
  rw [exists_middle_iff, reducedAttains_iff]
  exact ⟨A ++ B.reverse, by simp [ha, hb], by
    rw [out_append, out_reverse, hu, hv, mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩

namespace JoinedWords

variable (J : JoinedWords r s)

/-- The original flaggings have the prescribed halves and pairing. No length or
reducedness condition is imposed. -/
def Fits (p : FlagPair r s) : Prop :=
  p.1.map Prod.fst = J.A ∧ p.2.map Prod.fst = J.B ∧
    ∃ u v, out p.1 = J.firstOut u v ∧ out p.2 = J.secondOut u v

variable {J} {p q : FlagPair r s}

/-- Forget the two shortest-path and reducedness conditions. -/
theorem Solution.fits (hp : J.Solution p) : J.Fits p := by
  obtain ⟨u, v, _, _, ha, hb⟩ := hp
  exact ⟨ha.1, hb.1, u, v, ha.2.1, hb.2.1⟩

/-- From any realization of the prescribed halves and pairing obtain a shortest
one in the same two available words. Split the two grids independently, then
reduce each of the two joined words. -/
theorem Fits.exists_solution (hp : J.Fits p) : ∃ q, J.Solution q := by
  obtain ⟨ha, hb, u, v, h₁, h₂⟩ := hp
  have a : Attains J.A (J.firstOut u v) := ⟨_, ha, h₁⟩
  have b : Attains J.B (J.secondOut u v) := ⟨_, hb, h₂⟩
  obtain ⟨U, Y, hA⟩ := J.first.exists_words a (J.first.blocks.blockSum_mul _ _)
  obtain ⟨X, V, hB⟩ := J.second.exists_words b (J.second.blocks.blockSum_mul _ _)
  rw [firstOut, hA] at a
  rw [secondOut, hB] at b
  obtain ⟨u', hu, hv, hd⟩ := exists_middle_of_meet (d := J.d) a.1
    (attains_mirror_iff.mpr b.2)
  obtain ⟨v', hx, hy, he⟩ := exists_middle_of_meet (d := J.e) b.1
    (attains_mirror_iff.mpr a.2)
  have hu' : Attains J.A (J.firstOut u' v') :=
    (hA _ _).mpr ⟨hu, attains_mirror_iff.mp hy⟩
  have hv' : Attains J.B (J.secondOut u' v') :=
    (hB _ _).mpr ⟨hx, attains_mirror_iff.mp hv⟩
  obtain ⟨q, hq⟩ := exists_atOrders_iff.mpr ⟨hd, he, hu', hv'⟩
  exact ⟨q, u', v', hq⟩

/-- A realization using at most as many flags as a solution is itself a solution.
The four nonnegative errors are the unused length in each original word and the
excess length at each cut. -/
theorem Fits.solution_of_le (hp : J.Fits p) (hq : J.Solution q)
    (hle : flags p.1 + flags p.2 ≤ flags q.1 + flags q.2) : J.Solution p := by
  obtain ⟨ha, hb, u, v, h₁, h₂⟩ := hp
  rw [hq.flags_eq] at hle
  have f₁ : inv (out p.1) ≤ flags p.1 := by simpa using inv_mul_out_le 1 p.1
  have f₂ : inv (out p.2) ≤ flags p.2 := by simpa using inv_mul_out_le 1 p.2
  have e₁ : inv (out p.1) = inv J.ρ + inv u + inv (J.e⁻¹ * v) := by
    rw [h₁, firstOut, J.first.inv_blockSum, inv_mirror]
  have e₂ : inv (out p.2) = inv J.τ + inv v + inv (J.d⁻¹ * u) := by
    rw [h₂, secondOut, J.second.inv_blockSum, inv_mirror]
  have := path_length_eq J.d u
  have := path_length_eq J.e v
  refine ⟨u, v, ?_, ?_, ⟨ha, h₁, ?_⟩, hb, h₂, ?_⟩ <;> try unfold Shortest
  all_goals omega

/-- The minimum-length criterion for the given membership and pairing, including
the case in which the two original words have no qualifying pair. -/
theorem solution_iff_minimum :
    J.Solution p ↔ J.Fits p ∧ ∀ q, J.Fits q → flags p.1 + flags p.2 ≤ flags q.1 + flags q.2 := by
  constructor
  · intro hp
    refine ⟨hp.fits, fun q hq => ?_⟩
    by_contra! he
    have hs := hq.solution_of_le hp he.le
    rw [hs.flags_eq, hp.flags_eq] at he
    exact lt_irrefl _ he
  · rintro ⟨hf, hmin⟩
    obtain ⟨q,hq⟩ := hf.exists_solution
    exact hf.solution_of_le hq (hmin q hq.fits)

end JoinedWords
end SymFun.HookRibbon.Words
