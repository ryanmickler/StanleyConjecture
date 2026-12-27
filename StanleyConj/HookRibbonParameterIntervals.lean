import StanleyConj.HookRibbonBooleanIntervals
import StanleyConj.HookRibbonFiniteMatching

/-!
# Assigning circular intervals to a second list of generators

The prefix intervals are those of Codex, `bdd_circular_heights.md` §4 at `52e4bc7`. The
comparison with the circular intervals involves two monomial orders. We use a single system
of parameters in their common quotient. Once the two finite linear-algebra tests and the
count and moment inequalities hold, the prefix generators receive pairwise disjoint circular
intervals with the prescribed lower sizes. The construction only uses the Boolean partition
of the circular complex. The proof of the finite tests is separate.
-/

namespace SymFun.HookRibbon

open Finset

namespace Shelling

variable {E : Type} [DecidableEq E] {m : ℕ} {D F : Fin m → Finset E}

/-- Two distinct indices of a Boolean partition cannot contain
each other's lower endpoints. Otherwise their intersection belongs
to both intervals. -/
theorem BooleanIntervals.not_cross (h : BooleanIntervals D F)
    {i j : Fin m} (hne : i ≠ j) : ¬ (D i ⊆ F j ∧ D j ⊆ F i) := by
  rintro ⟨hi,hj⟩
  have hface : F i ∩ F j ∈ faces F := mem_faces.mpr ⟨i, inter_subset_left⟩
  exact hne ((h.2 _ hface).unique ⟨subset_inter (h.1 i) hi, inter_subset_left⟩
    ⟨subset_inter hj (h.1 j), inter_subset_right⟩)

end Shelling

namespace Circular

variable {a b m n : ℕ} {X K M : Type} [Field K] [AddCommGroup M] [Module K M]

/-- The common generator degree bound for the two matrix lines is the
size of a circular facet. -/
abbrev facetSize (a b : ℕ) := (a+b+1)^2-1

/-- The two parameter tests in a common quotient. The circular
products must be independent through cutoff `n`. Each circular
restriction monomial must be spanned by products of the prefix
generators of at most that degree. Coefficients in the latter test
are scalars in the same field as in the former. -/
def ParameterTests (P : Finset X) (r : X → ℕ) (D : Fin m → Finset (Site (a+b+1)))
    (n : ℕ) (L : (Fin (facetSize a b) →₀ ℕ) → M →ₗ[K] M) (c : Fin m → M) (g : X → M) : Prop :=
  (∀ α β x, L α (L β x) = L (α+β) x) ∧
  LinearIndependent K (fun z : Fin m × ↥(fullPowers (facetSize a b) n) => L z.2.val (c z.1)) ∧
  ∀ i, c i ∈ Submodule.span K {x | ∃ (j : P) (β : Fin (facetSize a b) →₀ ℕ),
    r j.val + β.degree ≤ (D i).card ∧ x = L β (g j.val)}

/-- **Matching with disjoint circular intervals.** The two finite
parameter tests, the facet count bound and the first moment inequality
suffice. Upper and lower sets are returned as functions on all generator
labels, with the assertions restricted to `P`. This form can be used
directly in `prefixCountBound_of_intervals` for the prefix family. -/
theorem ParameterTests.intervals {P : Finset X} {r : X → ℕ}
    {D F : Fin m → Finset (Site (a+b+1))}
    {L : (Fin (facetSize a b) →₀ ℕ) → M →ₗ[K] M} {c : Fin m → M} {g : X → M}
    (h : ParameterTests (a := a) (b := b) P r D n L c g)
    (hf : univ.image F = circularFacets a b) (hp : Shelling.BooleanIntervals D F)
    (hn : P.card ≤ m) (hd : ∑ i, (D i).card ≤ ∑ j ∈ P, r j)
    (hcut : matchingCutoff P.card (facetSize a b) (facetSize a b) ≤ n) :
    ∃ R H : X → Finset (Site (a+b+1)),
      (∀ j ∈ P, H j ∈ circularFacets a b) ∧ (∀ j ∈ P, R j ⊆ H j) ∧
      (∀ j ∈ P, (R j).card = r j) ∧
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j → ¬ (R i ⊆ H j ∧ R j ⊆ H i)) := by
  classical
  have hF (i : Fin m) : F i ∈ circularFacets a b := hf ▸ mem_image_of_mem _ (mem_univ i)
  have hsize (i : Fin m) : (D i).card ≤ facetSize a b :=
    (card_le_card (hp.1 i)).trans_eq (card_facet (hF i))
  obtain ⟨e,he⟩ := restriction_equiv_of_products L h.1 c (fun j : P => g j.val)
    (fun i => (D i).card) (fun j : P => r j.val) hsize
    (by simpa using hcut) h.2.1 h.2.2 (by simpa using hn) (by
      rw [← Finset.sum_attach P r] at hd
      exact hd)
  let T (f : Fin m → Finset (Site (a+b+1))) (i : X) :=
    if hi : i ∈ P then f (e.symm ⟨i,hi⟩) else ∅
  refine ⟨T D, T F, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [T, dite_eq_left hj]
    exact hF _
  · intro j hj
    simp only [T, dite_eq_left hj]
    exact hp.1 _
  · intro j hj
    simp only [T, dite_eq_left hj, ← he, Equiv.apply_symm_apply]
  · intro i hi j hj hne
    simp only [T, dite_eq_left hi, dite_eq_left hj]
    exact hp.not_cross (fun eq => hne (congrArg Subtype.val (e.symm.injective eq)))

end Circular

end SymFun.HookRibbon
