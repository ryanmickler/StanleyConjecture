import StanleyConj.HookRibbonRestrictionMatching
import StanleyConj.HookRibbonInitialGrowth

/-!
# Finite degree comparison for the two restriction lists

The potential parameter modules here have `d` variables. To verify
Hall's condition it suffices to compare the columns obtained by
multiplying every circular restriction monomial by full-support
parameter monomials up to one explicit degree. There is no freeness
assumption over a polynomial ring in this argument.

If `k` prefix generators are available and the permitted coefficient
degree is `b`, put `n = d + (k+1) b d`. A single column, multiplied by the
full-support monomials through degree `n`, gives `n.choose d` columns.
An expression with coefficients of degree at most `b` uses at most
`(n+b).choose d` columns per allowed generator. The difference
between those counts, even repeated `k` times, is smaller than one
whole family. Thus a matching of the multiplied columns forces a
matching of the original generators.
-/

namespace SymFun.HookRibbon.Circular

open Finset

/-- An upper cutoff for parameter degrees. The three arguments
are the number of generators, the parameter dimension and the
coefficient degree bound. -/
def matchingCutoff (k d b : ℕ) : ℕ := d + (k+1)*b*d

/-- At the chosen cutoff, losing one generator cannot be compensated
by the extra coefficient degrees on the available generators. -/
theorem choose_detects_count {k d b n i j : ℕ}
    (hcut : matchingCutoff k d b ≤ n) (hj : j ≤ k)
    (h : i * n.choose d ≤ j * (n+b).choose d) : i ≤ j := by
  cases d with
  | zero => simpa using h
  | succ d =>
    have hs := choose_shift_bound (n+b) b d
    rw [Nat.add_sub_cancel] at hs
    have he : d + (k+1)*b*(d+1) < n+b := by
      unfold matchingCutoff at hcut
      omega
    have small := choose_dominates he
    have hb : j * (n+b).choose (d+1) ≤
        j * n.choose (d+1) + j*b * (n+b).choose d := by
      simpa only [Nat.mul_add, Nat.mul_assoc] using Nat.mul_le_mul_left j hs
    by_contra! hji
    have hi := Nat.mul_le_mul_right (n.choose (d+1)) (show j+1 ≤ i from hji)
    rw [Nat.succ_mul] at hi
    have extra : j*b * (n+b).choose d < n.choose (d+1) := by
      have hbig : (j+1)*b * (n+b).choose d ≤ (k+1)*b * (n+b).choose d := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      rw [Nat.succ_mul, Nat.add_mul] at hbig
      omega
    omega

variable {ι κ K M : Type} [Fintype κ] [Field K] [AddCommGroup M] [Module K M]
  {d n b : ℕ}

/-- Index the parameter products by exponents of full support.
Restricting to full support makes the family stable under multiplying
by an arbitrary parameter monomial, with the cutoff increased. -/
noncomputable def fullPowers (d n : ℕ) : Finset (Fin d →₀ ℕ) :=
  exactSupportBall univ n

/-- The exponents of full support are counted by a single binomial. -/
theorem fullPowers_card (d n : ℕ) : Fintype.card (fullPowers d n) = n.choose d := by
  rw [Fintype.card_coe, fullPowers, card_exactSupportBall, card_univ, Fintype.card_fin]

/-- An independent family of products through the cutoff and a
spanning family through the enlarged cutoff suffice for a matching
of the generators. Only the original allowed indices may appear in
the expression for each product. -/
theorem match_of_truncated_products (allowed : ι → Finset κ)
    (c : ι × ↥(fullPowers d n) → M) (g : κ × ↥(fullPowers d (n+b)) → M)
    (hc : LinearIndependent K c)
    (hs : ∀ z, c z ∈ Submodule.span K
      (g '' ((allowed z.1 ×ˢ univ : Finset (κ × ↥(fullPowers d (n+b)))) : Set _)))
    (hcut : matchingCutoff (Fintype.card κ) d b ≤ n) :
    ∃ f : ι ↪ κ, ∀ i, f i ∈ allowed i := by
  classical
  obtain ⟨f,hf⟩ := match_independent_spans c g (fun z => allowed z.1 ×ˢ univ) hc hs
  suffices ∀ s : Finset ι, s.card ≤ (s.biUnion allowed).card by
    obtain ⟨e, he, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective allowed).mp this
    exact ⟨⟨e,he⟩,hmem⟩
  intro s
  have h : (s ×ˢ (univ : Finset ↥(fullPowers d n))).card ≤
      ((s.biUnion allowed) ×ˢ (univ : Finset ↥(fullPowers d (n+b)))).card := by
    refine Finset.card_le_card_of_injOn f ?_ f.injective.injOn
    intro z hz
    obtain ⟨hi, hpow⟩ := mem_product.mp (hf z)
    exact mem_product.mpr ⟨mem_biUnion.mpr ⟨z.1, (mem_product.mp hz).1, hi⟩, hpow⟩
  rw [card_product, card_product, card_univ, card_univ, fullPowers_card, fullPowers_card] at h
  exact choose_detects_count hcut (card_le_univ _) h

/-- Full support is preserved by adding an exponent. The shift of
the cutoff only has to pay for the degree of that exponent. -/
theorem fullPowers_add {α β : Fin d →₀ ℕ} (ha : α ∈ fullPowers d n)
    (hb : β.degree ≤ b) : α+β ∈ fullPowers d (n+b) := by
  obtain ⟨h₁,h₂⟩ := mem_exactSupportBall.mp ha
  refine mem_exactSupportBall.mpr ⟨by rw [map_add]; exact Nat.add_le_add h₁ hb, ?_⟩
  apply eq_univ_of_forall
  intro i
  have hi : α i ≠ 0 := Finsupp.mem_support_iff.mp (h₂.symm ▸ mem_univ i)
  rw [Finsupp.mem_support_iff, Finsupp.add_apply]
  omega

variable [Fintype ι]

/-- **Finite transfer of restriction sizes.** Write `L α` for
multiplication by the parameter monomial of exponent `α`. It suffices
to span each circular generator by prefix products up to its own
degree and prove independence of full-support circular products up
to the matching cutoff. The cardinality and degree comparisons then
force a degree-preserving bijection. No assumption about other
elements of the ambient module is used. -/
theorem restriction_equiv_of_products
    (L : (Fin d →₀ ℕ) → M →ₗ[K] M) (hL : ∀ α β x, L α (L β x) = L (α+β) x)
    (c : ι → M) (g : κ → M) (s : ι → ℕ) (r : κ → ℕ)
    (hb : ∀ i, s i ≤ b) (hcut : matchingCutoff (Fintype.card κ) d b ≤ n)
    (hc : LinearIndependent K (fun z : ι × ↥(fullPowers d n) => L z.2.val (c z.1)))
    (hs : ∀ i, c i ∈ Submodule.span K
      {x | ∃ (j : κ) (β : Fin d →₀ ℕ), r j + β.degree ≤ s i ∧ x = L β (g j)})
    (hn : Fintype.card κ ≤ Fintype.card ι) (hd : ∑ i, s i ≤ ∑ j, r j) :
    ∃ e : ι ≃ κ, ∀ i, r (e i) = s i := by
  classical
  let allowed := fun i => univ.filter fun j => r j ≤ s i
  let G := fun z : κ × ↥(fullPowers d (n+b)) => L z.2.val (g z.1)
  have hspan (z : ι × ↥(fullPowers d n)) :
      L z.2.val (c z.1) ∈ Submodule.span K
        (G '' ((allowed z.1 ×ˢ univ : Finset (κ × ↥(fullPowers d (n+b)))) : Set _)) := by
    rw [← Submodule.mem_comap]
    refine (Submodule.span_le.mpr ?_) (hs z.1)
    rintro _ ⟨j, β, hβ, rfl⟩
    have he : β.degree ≤ b := (Nat.le_add_left _ _).trans (hβ.trans (hb z.1))
    have hj : j ∈ allowed z.1 := mem_filter.mpr ⟨mem_univ _, (Nat.le_add_right _ _).trans hβ⟩
    apply Submodule.mem_comap.mpr
    rw [hL]
    apply Submodule.subset_span
    exact ⟨(j,⟨_,fullPowers_add z.2.property he⟩), mem_product.mpr ⟨hj,mem_univ _⟩, rfl⟩
  obtain ⟨f,hf⟩ := match_of_truncated_products allowed _ G hc hspan hcut
  exact degree_equiv_of_injection s r f (fun i => (mem_filter.mp (hf i)).2) hn hd

end SymFun.HookRibbon.Circular
