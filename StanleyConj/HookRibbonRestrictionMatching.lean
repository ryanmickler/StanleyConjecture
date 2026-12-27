import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Matching restriction degrees by Hall's theorem

In the common parameter module of the two initial orders, suppose
the circular restriction monomials are independent, and each is
spanned by the prefix monomials of no higher degree. Hall's theorem
then matches distinct circular monomials to distinct prefix generators.
If the prefix family is no larger and its total degree is at least
the circular one, this is a bijection preserving every degree.

This is an alternative to the determinant step of the comparison.
The parameter ring need not be a field. Neither the spanning family
nor the full ambient module is assumed to be free.
-/

namespace SymFun.HookRibbon.Circular

open Finset Module

variable {R M ι κ : Type*} [Semiring R] [Nontrivial R] [StrongRankCondition R]
  [AddCommMonoid M] [Module R M]

/-- Each independent vector is in the span of an assigned finite
set of generators. The rank inequality verifies Hall's condition
for every subfamily, so the choices can be made without repetition.
The generator family itself can be linearly dependent. -/
theorem match_independent_spans (c : ι → M) (g : κ → M) (allowed : ι → Finset κ)
    (hc : LinearIndependent R c)
    (h : ∀ i, c i ∈ Submodule.span R (g '' (allowed i : Set κ))) :
    ∃ f : ι ↪ κ, ∀ i, f i ∈ allowed i := by
  classical
  suffices ∀ s : Finset ι, s.card ≤ (s.biUnion allowed).card by
    obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective allowed).mp this
    exact ⟨⟨f,hf⟩, hmem⟩
  intro s
  let u := s.biUnion allowed
  let v := fun i : s => c i
  let w := fun j : u => g j
  have hv : LinearIndependent R v := hc.comp _ Subtype.val_injective
  have sub : Submodule.span R (Set.range v) ≤ Submodule.span R (Set.range w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_mono ?_ (h i)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨⟨j, mem_biUnion.mpr ⟨i,i.2,hj⟩⟩, rfl⟩
  let := Module.Finite.span_of_finite R (Set.finite_range w)
  calc
    s.card = finrank R (Submodule.span R (Set.range v)) := by
      rw [finrank_span_eq_card hv, Fintype.card_coe]
    _ ≤ finrank R (Submodule.span R (Set.range w)) := Submodule.finrank_mono sub
    _ ≤ (Set.range w).toFinset.card := finrank_span_le_card _
    _ ≤ u.card := by rw [Set.toFinset_card, ← Fintype.card_coe]; exact Fintype.card_range_le w

variable [Fintype ι] [Fintype κ]


/-- An injection matching generators to degrees no greater than
their own is a degree-preserving equivalence if the counts and
total degrees give the two reverse inequalities. -/
theorem degree_equiv_of_injection (s : ι → ℕ) (r : κ → ℕ) (f : ι ↪ κ)
    (hf : ∀ i, r (f i) ≤ s i)
    (hn : Fintype.card κ ≤ Fintype.card ι) (hd : ∑ i, s i ≤ ∑ j, r j) :
    ∃ e : ι ≃ κ, ∀ i, r (e i) = s i := by
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, le_antisymm (Fintype.card_le_of_injective f f.injective) hn⟩)
  have he : ∀ i ∈ (univ : Finset ι), r (e i) ≤ s i :=
    fun i _ => hf i
  have hsum : ∑ i, r (e i) = ∑ i, s i :=
    le_antisymm (sum_le_sum he) (by rw [e.sum_comp r]; exact hd)
  exact ⟨e, fun i => (sum_eq_sum_iff_of_le he).mp hsum i (mem_univ _)⟩

/-- **Restriction degree matching.** The vector of degree `s i` is
spanned by generators of degrees at most `s i`. If there are no more
generators than independent vectors and the sum of generator degrees
is at least the sum of the independent degrees, the two lists agree
after a permutation. -/
theorem restriction_degree_equiv (c : ι → M) (g : κ → M) (s : ι → ℕ) (r : κ → ℕ)
    (hc : LinearIndependent R c)
    (hs : ∀ i, c i ∈ Submodule.span R (g '' {j | r j ≤ s i}))
    (hn : Fintype.card κ ≤ Fintype.card ι) (hd : ∑ i, s i ≤ ∑ j, r j) :
    ∃ e : ι ≃ κ, ∀ i, r (e i) = s i := by
  classical
  let allowed := fun i => univ.filter fun j => r j ≤ s i
  obtain ⟨f, hf⟩ := match_independent_spans c g allowed hc (by simpa [allowed] using hs)
  exact degree_equiv_of_injection s r f (fun i => (mem_filter.mp (hf i)).2) hn hd

/-- The matching gives equality of the filtered counts at every
cutoff. The term for a facet of size `d` and lower endpoint of size
`r` counts monomials supported in its interval through degree `n`. -/
theorem restriction_choose_eq (c : ι → M) (g : κ → M) (s : ι → ℕ) (r : κ → ℕ)
    (hc : LinearIndependent R c)
    (hs : ∀ i, c i ∈ Submodule.span R (g '' {j | r j ≤ s i}))
    (hn : Fintype.card κ ≤ Fintype.card ι) (hd : ∑ i, s i ≤ ∑ j, r j)
    (n d : ℕ) :
    ∑ j, (n + d - r j).choose d = ∑ i, (n + d - s i).choose d := by
  obtain ⟨e, he⟩ := restriction_degree_equiv c g s r hc hs hn hd
  rw [← e.sum_comp (fun j => (n+d-r j).choose d)]
  simp only [he]

end SymFun.HookRibbon.Circular
