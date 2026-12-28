import StanleyConj.UnionPluckerChart
import StanleyConj.UnionPluckerDescent
import StanleyConj.UnionPluckerTrace

/-!
# From the span Γ to the union correspondence

This completes step 2 of the proof in `notes/grojnowski_union/grassmannian_section.md`. If
`segrePlucker P Q` lies in `Γ`, the kernels of `P` and `Q` are ideals (`UnionPluckerTrace`), so they
are points of Hilbert charts (`UnionPluckerChart`), and `inputAlternant` is defined on the ordered
output (`UnionPluckerDescent`). By step 1 the triple lies on the union correspondence.
-/

namespace UnionCorr.Plucker
noncomputable section

variable {S : Type} [CommRing S] [Algebra ℂ S] [IsLocalRing S]
  {lam : YoungDiagram} {a b : ℕ} (p : ChartRing lam →ₐ[ℂ] S)
  (e : Cell lam ≃ Fin a ⊕ Fin b)
  {P : Matrix (Fin a) (Cell lam) S} {Q : Matrix (Fin b) (Cell lam) S}

/-- Let `a` and `b` be positive, and let `P` and `Q` have right inverses. If `segrePlucker P Q` lies
in `Γ`, then the pair `(P, Q)` comes from the union correspondence. The kernels of `P` and `Q` are
not assumed to be ideals. -/
theorem hasUnionInputs_of_mem_gammaSpan (ha : 0 < a) (hb : 0 < b)
    (hP : IsSplitQuotient P) (hQ : IsSplitQuotient Q)
    (h : segrePlucker P Q ∈ gammaSpan p e) : HasUnionInputs p P Q := by
  obtain ⟨h₁, h₂⟩ := mul_mem_ker_of_mem_gammaSpan p e hP hQ h
  obtain ⟨μ, u, hu, hm⟩ := exists_matchesQuotient p P hP h₁
  obtain ⟨ν, v, hv, hn⟩ := exists_matchesQuotient p Q hQ h₂
  let s : Fin a ≃ Cell μ := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hu.symm)
  let t : Fin b ≃ Cell ν := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hv.symm)
  have hμ := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) (s ⟨0, ha⟩).2
  have hν := ν.up_left_mem (Nat.zero_le _) (Nat.zero_le _) (t ⟨0, hb⟩).2
  apply (hasUnionInputs_iff p ha hb e P Q).mpr
  exact ⟨μ, ν, u, v, hμ, hν, hu, hv, hm, hn,
    factorsThroughOutput_of_mem_gammaSpan p u v s t e hμ hν hP hQ hm hn h⟩

end
end UnionCorr.Plucker
