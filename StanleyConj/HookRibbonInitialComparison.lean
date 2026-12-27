import StanleyConj.HookRibbonInitialFiltered
import StanleyConj.HookRibbonInitialGrowth

/-!
# Comparing ordinary Hilbert functions and a proposed complex

This implements a finite version of the Hilbert comparison in Codex,
`bdd_circular_heights.md` §3, and a leading coefficient argument as in
`bdd_circular_facets.md` §5 at 52e4bc7. The lower comparison uses just
one cutoff. The upper comparison needs only a lower bound on growth,
once the nonfaces are known to lead relations.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset MvPolynomial

variable {E K : Type} [Field K] [DecidableEq E]

/-- A finite comparison at cutoff `N`. The quotient has at most
the proposed dimension, and none of the nonzero relation
rows through that cutoff leads at a face. -/
def TruncatedComparison (m : MonomialOrder.{0,0} E) (V : Submodule K (MvPolynomial E K))
    (Δ : Finset (Finset E)) (N : ℕ) : Prop :=
  filteredHilbert V N ≤ ∑ S ∈ Δ, N.choose S.card ∧
    ∀ f ∈ V, f ≠ 0 → (m.degree f).degree ≤ N → (m.degree f).support ∉ Δ

variable [Finite E] {m : MonomialOrder.{0,0} E} {V : Submodule K (MvPolynomial E K)}
  {Δ : Finset (Finset E)} {N : ℕ}

/-- The rank comparison leaves room for precisely the exponents on
faces. It gives the leading terms simultaneously, without constructing
a separate straightening for each prescribed support. -/
theorem TruncatedComparison.exact (h : TruncatedComparison m V Δ N) (hm : DegreeFirst m) :
    standardBall m V N = faceBall Δ N := by
  have hcard := h.1
  rw [hm.filteredHilbert_eq, ← card_faceBall] at hcard
  apply Eq.symm
  apply eq_of_subset_of_card_le _ hcard
  intro d hd
  obtain ⟨hd,hΔ⟩ := mem_filter.mp hd
  refine mem_standardBall.mpr ⟨mem_degreeBall.mp hd, ?_⟩
  rintro ⟨f,hf,hf0,rfl⟩
  exact h.2 f hf hf0 (mem_degreeBall.mp hd) hΔ

/-- The Hilbert test produces a relation of every prescribed nonface
degree through the cutoff. -/
theorem TruncatedComparison.leader (h : TruncatedComparison m V Δ N) (hm : DegreeFirst m)
    {d : E →₀ ℕ} (hd : d.degree ≤ N) (hn : d.support ∉ Δ) :
    ∃ f ∈ V, f ≠ 0 ∧ m.degree f = d := by
  by_contra hx
  have he := mem_standardBall.mpr ⟨hd,hx⟩
  rw [h.exact hm] at he
  exact hn (mem_filter.mp he).2

/-- When all nonfaces lead relations, the standard exponents are
supported on faces. -/
theorem standardBall_subset_faceBall
    (hl : ∀ d : E →₀ ℕ, d.support ∉ Δ → ∃ f ∈ V, f ≠ 0 ∧ m.degree f = d) (n : ℕ) :
    standardBall m V n ⊆ faceBall Δ n := by
  intro d hd
  obtain ⟨hb,hn⟩ := mem_standardBall.mp hd
  exact mem_filter.mpr ⟨mem_degreeBall.mpr hb, not_not.mp fun h => hn (hl d h)⟩

/-- A forbidden monomial supported on a face `F` removes at least a
shifted copy of *all* exact-support monomials on `F` from the count.
Here the forbidden monomial and all its multiples lead relations. -/
theorem hilbert_loss_of_forbidden {d : E →₀ ℕ} {F : Finset E}
    (hm : DegreeFirst m) (hd : d.support ⊆ F) (hF : F ∈ Δ)
    (hl : ∀ e : E →₀ ℕ, e.support ∉ Δ → ∃ f ∈ V, f ≠ 0 ∧ m.degree f = e)
    (hx : ∀ e : E →₀ ℕ, d ≤ e → ∃ f ∈ V, f ≠ 0 ∧ m.degree f = e)
    (n : ℕ) : filteredHilbert V n + (n-d.degree).choose F.card ≤
      ∑ S ∈ Δ, n.choose S.card := by
  classical
  rw [hm.filteredHilbert_eq, ← card_faceBall, ← card_exactSupportBall]
  by_cases hb : d.degree ≤ n
  · let T := (exactSupportBall F (n-d.degree)).image (fun e => e + d)
    have hs : T ⊆ faceBall Δ n := by
      intro e he
      obtain ⟨e,hpre,rfl⟩ := mem_image.mp he
      obtain ⟨hdeg,hs⟩ := mem_exactSupportBall.mp hpre
      refine mem_filter.mpr ⟨mem_degreeBall.mpr ?_, ?_⟩
      · rw [map_add]
        omega
      · rwa [Finsupp.support_add_eq_union, hs, union_eq_left.mpr hd]
    have hdis : Disjoint (standardBall m V n) T := by
      refine disjoint_left.mpr fun e he ht => ?_
      obtain ⟨e,_,rfl⟩ := mem_image.mp ht
      exact (mem_standardBall.mp he).2 (hx _ le_add_self)
    have hh := card_le_card (union_subset (standardBall_subset_faceBall hl n) hs)
    rwa [card_union_of_disjoint hdis, show T.card = _ from
      card_image_of_injective _ (add_left_injective d)] at hh
  · have hpos : 0 < F.card := by
      apply card_pos.mpr
      by_contra h
      have he : d.support = ∅ :=
        subset_empty.mp ((not_nonempty_iff_eq_empty.mp h) ▸ hd)
      rw [Finsupp.support_eq_empty] at he
      simp [he] at hb
    rw [card_exactSupportBall, Nat.choose_eq_zero_of_lt (by omega : n-d.degree < F.card), add_zero]
    exact card_le_card (standardBall_subset_faceBall hl n)

/-- Leading coefficient comparison. If nonfaces lead and the quotient
has at least the growth predicted by the largest faces, then no
monomial supported in a largest face can lead along with its multiples. -/
theorem FacetGrowth.excludes {r : ℕ} (hm : DegreeFirst m)
    (h : FacetGrowth (filteredHilbert V) r (Δ.filter (fun S => S.card = r)).card)
    (hs : ∀ S ∈ Δ, S.card ≤ r)
    (hl : ∀ e : E →₀ ℕ, e.support ∉ Δ → ∃ f ∈ V, f ≠ 0 ∧ m.degree f = e)
    {d : E →₀ ℕ} {F : Finset E} (hd : d.support ⊆ F) (hF : F ∈ Δ) (hr : F.card = r)
    (hx : ∀ e : E →₀ ℕ, d ≤ e → ∃ f ∈ V, f ≠ 0 ∧ m.degree f = e) : False := by
  subst r
  exact h.no_missing_support hs d.degree (hilbert_loss_of_forbidden hm hd hF hl hx)

end SymFun.HookRibbon.Circular
