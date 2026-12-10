import StanleyConj.Hook21Zero
import StanleyConj.Hook21TwoCol
import StanleyConj.Hook21Domino
import StanleyConj.ZetaTarget

/-!
# Stanley's Conjecture 8.3 for `ν = (2, 1^k)`

`Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds :
Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k`: for every `μ`, `λ` and `k`, the Stanley
coefficient `g_T = ⟨J_μ J_{(2,1^k)}, J_λ⟩_α` is a polynomial in `α` with coefficients in `ℕ`.

By the double Pieri rule (`Hook21.jackPair_hook21`), `g_T = c_μ c_ν c'_λ g^P_T`. The cases:
* `λ/μ` a vertical `(k+2)`-strip in at least three columns (`c_T ≥ 2`):
  `Zeta.stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_holds`;
* a vertical strip in two columns (`c_T = 1`): `Hook21.natPoly_twoCol`;
* a vertical strip in one column (`c_T = 0`): `g^P_T = 0` (`Hook21.gP_oneCol`);
* a horizontal domino and a vertical `k`-strip (`c_T = 1`): `Hook21.natPoly_domino`;
* every other `λ`: `g^P_T = 0` (`Hook21.gP_eq_zero`).

Here `c_T` is the Littlewood–Richardson coefficient `c^λ_{μν}`, and `c_μ`, `c'_λ` are the products
of the lower hooks of `μ` and of the upper hooks of `λ` (`jackC`, `jackCU`).

**Sources.**
* R. P. Stanley, Adv. Math. 77 (1989), Conjecture 8.3, p. 110 (the statement for all triples).
* The proof for `ν = (2, 1^k)` is ours and unpublished: staircase.tex (Lemma 3.5 for `c_T = 1`)
  and the files named above.
-/

open YoungDiagram SymFun

noncomputable section

namespace UnionCorr

namespace Zeta

/-- **Stanley's Conjecture 8.3 for `ν = (2, 1^k)`.** Proof of
`stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k` (`ZetaLink.lean`), by the five cases of the
module docstring. -/
theorem stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds :
    stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k := by
  intro P hP μ lam k
  by_cases hL : LShaped μ lam k
  · exact stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_holds P hP μ lam k hL
  show NatPoly _
  rw [Hook21.jackPair_hook21 hP]
  by_cases hv : lam ∈ vStrips μ (k + 2)
  · have hcard : (KTT.stripCols μ lam).card = 1 ∨ (KTT.stripCols μ lam).card = 2 := by
      simp only [vStrips, Finset.mem_filter, PairForm.mem_partitionsOf] at hv
      obtain ⟨hsz, hle, hrow⟩ := hv
      have hlt : (KTT.stripCols μ lam).card < 3 := by
        by_contra h3
        exact hL ⟨⟨hle, hrow⟩, hsz, by omega⟩
      have hpos : 0 < (KTT.stripCols μ lam).card := by
        rw [Finset.card_pos, KTT.stripCols, Finset.image_nonempty, Finset.nonempty_iff_ne_empty]
        intro h0
        have hsub : lam.cells ⊆ μ.cells := Finset.sdiff_eq_empty_iff_subset.1 h0
        have := Finset.card_le_card hsub
        simp only [YoungDiagram.size] at hsz
        omega
      omega
    rcases hcard with h | h
    · rw [Hook21.gP_oneCol μ lam k hv h, mul_zero]
      exact NatPoly.zero
    · exact Hook21.natPoly_twoCol μ lam k hv h
  · by_cases hd : KTT.OneDoubleRow μ lam ∧ lam.size = μ.size + (k + 2)
    · exact Hook21.natPoly_domino μ lam k hd.1 hd.2
    · rw [Hook21.gP_eq_zero μ lam k hv hd, mul_zero]
      exact NatPoly.zero

end Zeta

end UnionCorr

end
