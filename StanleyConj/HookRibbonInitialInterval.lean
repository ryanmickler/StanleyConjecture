import StanleyConj.HookRibbonInitialExchange

/-!
# Mixed chains separated by one contraction

Codex, `bdd_circular_chains.md` §2, Lemma 3, and
`bdd_circular_heights.md` §2 (4), at 52e4bc7. For a shared middle index,
suppose that every smaller index reachable by an incoming edge already
occurs in a middle list. This includes the case of an interval covered
by the two lists with one index in common. The full contraction itself
has the prescribed leading term.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset
open scoped MonomialOrder

variable {p a b k l : ℕ}

/-- A nonzero full minor has no duplicate source or target index. -/
theorem rankMinor_injective {pos t : Bool} {s r : Fin k → Fin p}
    (h : rankMinor pos t s r ≠ 0) : Function.Injective s ∧ Function.Injective r := by
  constructor
  · intro i j he
    by_contra hn
    apply h
    unfold rankMinor
    exact Matrix.det_zero_of_column_eq hn (by intro z; simp [he])
  · intro i j he
    by_contra hn
    apply h
    unfold rankMinor
    apply Matrix.det_zero_of_row_eq hn
    funext z
    simp [he]

/-- Updating a slot to a different value that is already present
destroys injectivity. -/
theorem notMem_of_injective_update {s : Fin k → Fin p} {i : Fin k} {q : Fin p}
    (hne : q ≠ s i) (hin : Function.Injective (Function.update s i q)) : q ∉ Set.range s := by
  rintro ⟨z, hz⟩
  have hzi : z ≠ i := by rintro rfl; exact hne hz.symm
  apply hzi
  apply hin
  rw [Function.update_of_ne hzi, Function.update_self, hz]

/-- **A mixed leading monomial from one contraction.** The outgoing
sources `s` and incoming targets `v` meet at `s i = v j`. Every smaller
index either lies in their union or is strictly before all possible
incoming targets. The statement allows every size, orientation and
positive multiplicity in the ambient exponent `d`. -/
theorem exists_degree_of_covered_middle_fibre {pos t : Bool}
    {s r : Fin k → Fin (a+b+1)} {u v : Fin l → Fin (a+b+1)}
    (hs : StrictMono s) (hr : StrictMono r) (hu : StrictMono u) (hv : StrictMono v)
    (h₁ : ∀ x, (s x).val + t.toNat ≤ (r x).val)
    (h₂ : ∀ x, (u x).val + (!t).toNat ≤ (v x).val)
    (i : Fin k) (j : Fin l) (he : s i = v j)
    (hc : ∀ q < s i, q ∈ Set.range s ∨ q ∈ Set.range v ∨ ∀ z, q.val < (u z).val + (!t).toNat)
    {d : NCoord (a+b+1) →₀ ℕ}
    (hd : entryExponent pos t s r + entryExponent pos (!t) u v ≤ d) :
    ∃ f ∈ Pivot.fibreIdeal a b, f ≠ 0 ∧ (chainOrder (a+b+1)).degree f = d := by
  let m := KrullAux.someMonomialOrder (NCoord (a+b+1))
  let M := chainOrderWith m
  let f := fun q => rankMinor pos t (Function.update s i q) r
  let g := fun q => rankMinor pos (!t) u (Function.update v j q)
  let P := fun q => f q * g q
  let E := entryExponent pos t s r + entryExponent pos (!t) u v
  have hon : OnLine pos E := (onLine_add _ _ _).mpr
    ⟨(entryExponent_onLine_iff _ _ _ _).mpr h₁, (entryExponent_onLine_iff _ _ _ _).mpr h₂⟩
  have hA := rankMinor_diagonal m pos t hs hr h₁
  have hB := rankMinor_diagonal m pos (!t) hu hv h₂
  have hp : P (s i) = rankMinor pos t s r * rankMinor pos (!t) u v := by
    unfold P f g
    rw [Function.update_eq_self, he, Function.update_eq_self]
  have hm : M.Monic (P (s i)) := hp.symm ▸ hA.2.mul hB.2
  have hdeg : M.degree (P (s i)) = E := by
    rw [hp, M.degree_mul hA.2.ne_zero hB.2.ne_zero, hA.1, hB.1]
  have hpos : ⊥ < M.toSyn E := by
    rw [M.bot_eq_zero, M.toSyn_lt_iff_ne_zero]
    intro h
    have hz : E = 0 := (M.toSyn_eq_zero_iff _).mp h
    have heq := congrArg Finsupp.degree hz
    simp only [E, map_add, entryExponent_degree, map_zero] at heq
    have := i.isLt
    omega
  have hlt : M.degree (∑ q ∈ univ.erase (s i), P q) ≺[M] M.degree (P (s i)) := by
    rw [hdeg]
    apply lt_of_le_of_lt M.degree_sum_le
    apply (Finset.sup_lt_iff hpos).mpr
    intro q hq
    have hn := (mem_erase.mp hq).1
    by_cases hz : P q = 0
    · rw [hz, M.degree_zero, map_zero]
      exact hpos
    have hfg := mul_ne_zero_iff.mp (show f q * g q ≠ 0 from hz)
    have hq' : s i < q ∨ ∀ z, q.val < (u z).val + (!t).toNat := by
      rcases lt_or_gt_of_ne hn with hq | hq
      · rcases hc q hq with hq | hq | hq
        · exact (notMem_of_injective_update hn (rankMinor_injective hfg.1).1 hq).elim
        · exact (notMem_of_injective_update (he ▸ hn) (rankMinor_injective hfg.2).2 hq).elim
        · exact .inr hq
      · exact .inl hq
    obtain ⟨σ,hσ⟩ := degree_rankMinor_perm M _ _ _ _ hfg.1
    obtain ⟨τ,hτ⟩ := degree_rankMinor_perm M _ _ _ _ hfg.2
    unfold P
    rw [M.degree_mul hfg.1 hfg.2, hσ, hτ]
    exact exchange_lt m pos t s r u v i j he q hq' σ τ hon
  have hsum : (∑ q, P q) ∈ Pivot.fibreIdeal a b := sum_rankMinor_mul_mem_fibre pos t s r u v i j
  rw [← add_sum_erase _ _ (mem_univ (s i))] at hsum
  have hmon : M.Monic (P (s i) + ∑ q ∈ univ.erase (s i), P q) :=
    (M.leadingCoeff_add_of_lt hlt).trans hm
  exact exists_degree_of_le M hsum hmon.ne_zero (((M.degree_add_of_lt hlt).trans hdeg).le.trans hd)

/-- **A mixed leading monomial from one contraction.** The outgoing
sources `s` and incoming targets `v` meet at `s i = v j`. Every smaller
index either lies in their union or is strictly before all possible
incoming targets. The statement allows every size, orientation and
positive multiplicity in the ambient exponent `d`. -/
theorem exists_degree_of_covered_middle {pos t : Bool}
    {s r : Fin k → Fin (a+b+1)} {u v : Fin l → Fin (a+b+1)}
    (hs : StrictMono s) (hr : StrictMono r) (hu : StrictMono u) (hv : StrictMono v)
    (h₁ : ∀ x, (s x).val + t.toNat ≤ (r x).val)
    (h₂ : ∀ x, (u x).val + (!t).toNat ≤ (v x).val)
    (i : Fin k) (j : Fin l) (he : s i = v j)
    (hc : ∀ q < s i, q ∈ Set.range s ∨ q ∈ Set.range v ∨ ∀ z, q.val < (u z).val + (!t).toNat)
    {d : NCoord (a+b+1) →₀ ℕ}
    (hd : entryExponent pos t s r + entryExponent pos (!t) u v ≤ d) :
    ∃ f ∈ Zideal a b, f ≠ 0 ∧ (chainOrder (a+b+1)).degree f = d := by
  obtain ⟨f,hf,hn,he⟩ := exists_degree_of_covered_middle_fibre hs hr hu hv h₁ h₂ i j he hc hd
  exact ⟨f, pivotFibre_le_Zideal a b hf, hn, he⟩

end SymFun.HookRibbon.Circular
