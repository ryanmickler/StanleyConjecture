import StanleyConj.Hook21Zero
import StanleyConj.Hook21TwoCol
import StanleyConj.Hook21Domino
import StanleyConj.ZetaTarget

/-!
# Stanley's Conjecture 8.3 for `ν = (2, 1^k)`

For every `μ, λ` and `k ≥ 0`, the integral Jack pairing
`g_{μν;λ} = ⟨J_μ J_ν, J_λ⟩_α` belongs to `ℕ[α]`. The coefficient of `J_λ` in
the product is `g^λ_{μν} = g_{μν;λ}/j_λ`, where `j_λ` is its squared norm.
The theorem concerns the pairing before division by `j_λ`.

## Relation to the Macdonald theorem

Divide each integral Macdonald form by `(1-t)^size`, set `q = 1 + αγ`,
`t = 1 + γ` and take the constant term of the resulting polynomial in `γ`.
This gives the Jack pairing by `SymFun.bddPair_polynomial_with_jack_specialization`.
`Hook21BddTarget` proves nonnegativity in both variables. This module gives
an independent geometric proof of the constant term. `Hook21Combined` gives a second
proof without admissions. See `notes/hook_family/examples.md`.

## Proof by skew shape

The higher-multiplicity case uses the geometry in `ZetaTarget`. Elsewhere
`Hook21.jackPair_hook21` writes the pairing as `c_μ c_ν c'_λ g^P_T`, with
lower hook products `c_μ,c_ν`, upper hook product `c'_λ` and the double
Pieri expression `g^P_T` in the monic basis. Write `c_T` for the Schur
Littlewood–Richardson coefficient. A vertical strip has `k+2` boxes.

* At least three occupied columns in a vertical strip give `c_T ≥ 2`.
  The signed multidegree gives the nonnegative window factor in
  `stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_geometric_window`.
* Two columns in a vertical strip give `c_T = 1`. Use `Hook21.natPoly_twoCol`.
* One column in a vertical strip gives `c_T = 0`. Use `Hook21.gP_oneCol`.
* A horizontal domino and one box in each of `k` other rows give
  `c_T = 1`. Use `Hook21.natPoly_domino`.
* In every other case `Hook21.gP_eq_zero` gives zero, including size mismatch.

**Sources.** R. P. Stanley, *Some combinatorial properties of Jack symmetric
functions*, Adv. Math. 77 (1989), [Conjecture 8.3, p. 110](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=35),
states the conjecture for all triples. The hook proof is ours, as recorded
in `Hook21Pieri`, `Hook21Zero`, `Hook21TwoCol` and `Hook21Domino` and in `staircase.tex`,
Lemma 3.5 for `c_T = 1`.
-/

open YoungDiagram SymFun

noncomputable section

namespace UnionCorr

namespace Zeta

/-- Double Pieri proves the hook case of Conjecture 8.3 given nonnegativity for
vertical strips in at least three columns. Both proofs use the same one-column,
two-column, domino and vanishing cases. -/
theorem stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_of_l_shaped_triples
    (h : stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples) :
    stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k := by
  intro P hP μ lam k
  by_cases hL : LShaped μ lam k
  · exact h P hP μ lam k hL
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

/-- **Stanley's Conjecture 8.3 for `ν = (2, 1^k)`.** For every monic Jack family and all
`μ, λ, k`, the integral pairing `⟨J_μ J_ν, J_λ⟩_α` belongs to `ℕ[α]`. This proof uses the
signed multidegree of the window and the admissions listed in `ZetaTarget` for vertical
strips in at least three columns. The other four cases use double Pieri without admissions.
The pairing is also the constant term in `γ` of the normalized Macdonald coefficient, and
`stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds` (`Hook21Combined`)
proves the same statement through that constant term without admissions. The name
`_holds` belongs to that proof. This one was named `…_for_nu_eq_2_1k_holds` before the
rename of the two proofs. -/
theorem stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_of_geometric_window :
    stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k :=
  stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_of_l_shaped_triples
    stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_geometric_window

end Zeta

end UnionCorr

end
