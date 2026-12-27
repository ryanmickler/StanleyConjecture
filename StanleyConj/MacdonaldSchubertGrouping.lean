import StanleyConj.MacdonaldSchubertShuffle

/-!
# Grouping the individual contributions

Equation (2) of our `bottom_positions.md` (17 December 2026, version
`585b6fbf46c8`), for the ordered definition (6). The first input
occupies `S`, so the index of the column coefficient is `Sᶜ.card`.
This does not identify the ordered definition with the filling formula.
-/

noncomputable section
open Finset MvPolynomial MacCongruence
namespace SymFun.ColumnSplit
open Schubert

variable {n : ℕ} {P : YoungDiagram → SymFun QQt}

/-- The two lowered factors before summing over assignments. -/
def blockTable (f g : Alphabet n) : Table n :=
  fun J => lower Jᶜ (shiftOp macQ J f) * lower J g

/-- Equivariance of the two factors under simultaneous permutation of slots. -/
theorem blockTable_covariant {f g : Alphabet n} (hf : f.IsSymmetric) (hg : g.IsSymmetric) :
    Covariant (blockTable f g) univ := by
  intro x _ y _ J _
  let σ := Equiv.swap x y
  have hc : Jᶜ.map σ.toEmbedding = (J.map σ.toEmbedding)ᶜ := by
    simp only [compl_eq_univ_sdiff, Finset.map_sdiff, map_univ_equiv]
  change embed σ.toEmbedding _ = blockTable f g (J.map σ.toEmbedding)
  rw [blockTable, map_mul, embed_lower, embed_lower, shift_rename, hc,
    Equiv.coe_toEmbedding, hf σ, hg σ]
  rfl

/-- The sum of the normalized shuffles gives the localized column
expression, with the crossing factors in the order of `split`. -/
theorem words_eq_split (hp : IsMacdonaldP macQ macT P) (μ ν : YoungDiagram)
    {j : ℕ} (hj : j ≤ n) :
    words (positionPolynomial hp μ ν n j) n j =
      split (toPoly n (macJ macQ macT P μ)) (toPoly n (macJ macQ macT P ν)) j := by
  let f := toPoly n (macJ macQ macT P μ)
  let g := toPoly n (macJ macQ macT P ν)
  have h : Covariant (blockTable f g) (slots n n) := by
    rw [slots_self]
    exact blockTable_covariant (toPoly_isSymmetric _ _) (toPoly_isSymmetric _ _)
  rw [words_eq_weighted le_rfl hj h (positionPolynomial_spec hp μ ν n j), slots_self]
  simp only [weighted, blockTable, split, compl_eq_univ_sdiff, mul_assoc, f, g]

/-- On a symmetric polynomial the ordered functional gives the stable
scalar product with the shortened integral output. -/
theorem orderedFunctional_stable (hp : IsMacdonaldP macQ macT P)
    (lam : YoungDiagram) (f : SymFun QQt) :
    orderedFunctional hp lam (toPoly lam.length f) =
      macForm macQ macT f (macJ macQ macT P (shortened lam)) := by
  induction macJ_span hp (show f ∈ (⊤ : Submodule QQt (SymFun QQt)) from trivial)
      using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ρ,rfl⟩ := hx
    rcases le_or_gt ρ.length lam.length with h|h
    · rw [macJ, map_smul, map_smul, smul_eq_mul, macForm_smul_left,
        (orderedFunctional_spec hp lam).2 ρ h]
    have hn : ρ ≠ shortened lam := fun he => h.not_ge (he.symm ▸ shortened_length lam)
    rw [macJ_orthogonal hp hn, macJ, map_smul,
      macdonald1995_vi_eq_4_10_p_eq_zero_few_variables hp h, smul_zero, map_zero]
  | zero => rw [map_zero, map_zero, macForm_zero_left]
  | add _ _ _ _ a b => rw [map_add, map_add, form_add, a, b]
  | smul _ _ _ a => rw [map_smul, map_smul, smul_eq_mul, macForm_smul_left, a]

/-- The individual contributions with exactly `j` slots assigned to
the second input sum to the first-column coefficient `G_{T,j}`.
This includes `j` larger than the output length. -/
theorem sum_schubertCoefficient_card (hp : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) (j : ℕ) :
    ∑ I ∈ (univ : Finset (Fin lam.length)).powersetCard j,
      schubertCoefficient hp μ ν lam Iᶜ = columnCoefficient hp μ ν lam j := by
  by_cases hj : j ≤ lam.length
  · obtain ⟨p,hs,he⟩ := split_regular hp lam.length
      (macJ macQ macT P μ) (macJ macQ macT P ν) j
    obtain ⟨f,rfl⟩ := stable_lift hs
    have hcol := value_stable hp f lam
    rw [he] at hcol
    have hw := words_eq_split hp μ ν hj
    rw [words, slots_self, ← map_sum, ← he] at hw
    have hpoly := IsFractionRing.injective (Alphabet lam.length) (Localized lam.length) hw
    rw [← (isCoefficient_iff hp).mp (show IsCoefficient P μ ν lam j _ from hcol),
      ← orderedFunctional_stable hp, ← hpoly, map_sum]
    refine sum_congr rfl fun I hi => ?_
    have hc := (mem_powersetCard.mp hi).2
    rw [schubertCoefficient, compl_compl, card_compl, Fintype.card_fin, hc,
      map_smul, smul_eq_mul]
  · have hnot : j ∉ indices μ ν lam := fun h =>
      hj (Nat.lt_succ_iff.mp (mem_range.mp (indices_subset μ ν lam h)))
    have h0 : (univ : Finset (Fin lam.length)).powersetCard j = ∅ := by
      rw [← not_nonempty_iff_eq_empty, powersetCard_nonempty, card_univ, Fintype.card_fin]
      exact hj
    rw [h0, sum_empty, columnCoefficient_eq_zero_of_notMem hp hnot]

/-- Summing the individual contributions over all first-input positions
gives the Macdonald coefficient of the ordered triple. -/
theorem sum_schubertCoefficient (hp : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) :
    ∑ S : Finset (Fin lam.length), schubertCoefficient hp μ ν lam S =
      macPair macQ macT P μ ν lam := by
  have he : ∑ S : Finset (Fin lam.length), schubertCoefficient hp μ ν lam S =
      ∑ I ∈ (univ : Finset (Fin lam.length)).powerset, schubertCoefficient hp μ ν lam Iᶜ := by
    refine sum_bij' (fun S _ => Sᶜ) (fun I _ => Iᶜ) ?_ ?_ ?_ ?_ ?_ <;> simp
  rw [he, sum_powerset, card_univ, Fintype.card_fin]
  simp_rw [sum_schubertCoefficient_card hp μ ν lam]
  rw [← sum_columnCoefficient hp μ ν lam]
  exact (sum_subset (indices_subset μ ν lam)
    (fun _ _ hj => columnCoefficient_eq_zero_of_notMem hp hj)).symm

end SymFun.ColumnSplit
