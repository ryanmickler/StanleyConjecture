import StanleyConj.HookRibbonInitialMixed

/-!
# All forbidden chains on either line

Codex, `bdd_circular_chains.md`, §2, (2) and Lemma 3, at 52e4bc7.
Translate the finite predicate `Violates` to the interval in the
contraction argument. The resulting witnesses belong to the ideal of the
scheme fibre, before taking the radical.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset

variable {p a b : ℕ} {t pos : Bool}

/-- The lower and upper endpoints in the two-chain test give an
interval containing every outgoing source and incoming target.
A missing position below it is unreachable by any incoming source. -/
theorem Violates.exists_interval {x y : Finset (LSite p)} (h : Violates t x y)
    (hx : x.Nonempty) (hy : IsChain (!t) y) :
    ∃ W : Finset (Fin p), (∀ i ∈ x, i.src ∈ W) ∧ (∀ j ∈ y, j.tgt ∈ W) ∧
      W.card < x.card + y.card ∧
      ∀ q ∉ W, (∀ z ∈ W, z < q) ∨ ∀ j ∈ y, q.val < j.src.val + (!t).toNat := by
  let L := x.image (fun s => s.src.val) ∪ y.image (fun s => s.src.val + if t then 0 else 1)
  let U := x.image (fun s => s.src.val) ∪ y.image (fun s => s.tgt.val)
  obtain ⟨i,hi⟩ := hx
  have hL : L.Nonempty := ⟨_, mem_union_left _ (mem_image_of_mem _ hi)⟩
  have hU : U.Nonempty := ⟨_, mem_union_left _ (mem_image_of_mem _ hi)⟩
  let lo := L.min' hL
  let up := U.max' hU
  have hc : up + 2 ≤ x.card + y.card + lo := h _ (min'_mem L hL) _ (max'_mem U hU)
  have hx' (z) (hz : z ∈ x) : lo ≤ z.src.val ∧ z.src.val ≤ up :=
    ⟨min'_le L z.src.val (mem_union_left _ (mem_image_of_mem _ hz)),
     le_max' U z.src.val (mem_union_left _ (mem_image_of_mem _ hz))⟩
  have hy' (z) (hz : z ∈ y) : lo ≤ z.src.val + (!t).toNat := by
    have he : (!t).toNat = if t then 0 else 1 := by cases t <;> rfl
    rw [he]
    exact min'_le L _ (mem_union_right _ (mem_image_of_mem _ hz))
  let W := univ.filter fun z : Fin p => lo ≤ z.val ∧ z.val ≤ up
  refine ⟨W, fun z hz => mem_filter.mpr ⟨mem_univ _,hx' z hz⟩, ?_, ?_, ?_⟩
  · intro z hz
    have ht : z.src.val + (!t).toNat ≤ z.tgt.val := by
      rw [← hy.1 _ hz]
      exact z.property
    exact mem_filter.mpr ⟨mem_univ _, (hy' z hz).trans ht,
      le_max' U z.tgt.val (mem_union_right _ (mem_image_of_mem _ hz))⟩
  · have him : W.image Fin.val ⊆ Icc lo up := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact mem_Icc.mpr (mem_filter.mp hj).2
    have hb := card_le_card him
    rw [card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at hb
    have := hx' i hi
    omega
  · intro q hq
    by_cases hh : q.val < lo
    · exact .inr fun j hj => hh.trans_le (hy' j hj)
    · have hu : up < q.val := lt_of_not_ge fun hu =>
        hq (mem_filter.mpr ⟨mem_univ _, le_of_not_gt hh, hu⟩)
      exact .inl fun z hz => ((mem_filter.mp hz).2.2).trans_lt hu


/-- Enumerating a chain in any order gives valid sites and the
squarefree exponent of the chain. -/
theorem IsChain.enumerated_entries {x : Finset (LSite p)} (h : IsChain t x)
    (pos : Bool) (e : Fin x.card ≃ ↥x) :
    (∀ i, (e i).val.src.val + t.toNat ≤ (e i).val.tgt.val) ∧
    entryExponent pos t (fun i => (e i).val.src) (fun i => (e i).val.tgt) = lineExponent pos x := by
  constructor
  · intro i
    rw [← h.1 _ (e i).property]
    exact (e i).val.property
  · unfold entryExponent lineExponent
    rw [← sum_attach x]
    refine Fintype.sum_equiv e _ (fun j => Finsupp.single (lineCoord pos j.val) (1 : ℕ)) fun i => ?_
    rw [← h.1 _ (e i).property, lineEntry_site]
    rfl

/-- The two chains in a violation give a monic fibre relation with
their squarefree product as leading monomial, for either line and
any tie order. -/
theorem Violates.mixed_initial_fibre {x y : Finset (LSite (a+b+1))}
    (h : Violates t x y) (hx : IsChain t x) (hy : IsChain (!t) y) (hne : x.Nonempty)
    (m : MonomialOrder.{0,0} (NCoord (a+b+1))) (pos : Bool) :
    ∃ f ∈ Pivot.fibreIdeal a b, (chainOrderWith m).Monic f ∧
      (chainOrderWith m).degree f = lineExponent pos x + lineExponent pos y := by
  obtain ⟨W,hsW,hvW,hcard,hside⟩ := h.exists_interval hne hy
  obtain ⟨e,hs,hr⟩ := hx.enumerate
  obtain ⟨g,hu,hv⟩ := hy.enumerate
  obtain ⟨h₁,he⟩ := hx.enumerated_entries pos e
  obtain ⟨h₂,hg⟩ := hy.enumerated_entries pos g
  rw [← he, ← hg]
  refine mixed_interval_initial_fibre m pos t hs hr hu hv h₁ h₂
    (fun i => hsW _ (e i).property) (fun j => hvW _ (g j).property) hcard ?_
  intro q hq
  exact (hside q hq).imp_right fun hl j => hl _ (g j).property

/-- Any mixed violation contained in the support, with any additional
variables or multiplicities, gives a leading exponent in the fibre. -/
theorem exists_degree_of_mixed_violation_fibre {d : NCoord (a+b+1) →₀ ℕ}
    {x y : Finset (LSite (a+b+1))} (hxs : x ⊆ lineSupport pos d) (hys : y ⊆ lineSupport pos d)
    (hx : IsChain t x) (hy : IsChain (!t) y) (hne : x.Nonempty) (h : Violates t x y) :
    ∃ f ∈ Pivot.fibreIdeal a b, f ≠ 0 ∧ (chainOrder (a+b+1)).degree f = d := by
  obtain ⟨f,hf,hm,he⟩ := h.mixed_initial_fibre hx hy hne (KrullAux.someMonomialOrder _) pos
  have hdis : Disjoint x y := by
    apply disjoint_left.mpr
    intro i hi hj
    have heq := (hx.1 i hi).symm.trans (hy.1 i hj)
    cases t <;> contradiction
  have hd := lineExponent_le (union_subset hxs hys)
  rw [lineExponent, sum_union hdis] at hd
  exact exists_degree_of_le (chainOrder _) hf hm.ne_zero (he.le.trans hd)

/-- **Lemma 3 for the scheme fibre.** Every exponent failing any
single-line constraint is a leading exponent in the two-pivot fibre
ideal. This includes either orientation and all multiplicities. -/
theorem exists_degree_of_not_lineFace_fibre {d : NCoord (a+b+1) →₀ ℕ}
    (h : ¬LineFace (lineRank a b pos false) (lineRank a b pos true) (lineSupport pos d)) :
    ∃ f ∈ Pivot.fibreIdeal a b, f ≠ 0 ∧ (chainOrder (a+b+1)).degree f = d := by
  by_contra hn
  apply h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hc
    exact le_of_not_gt fun hk =>
      hn (exists_degree_of_rank_violation_fibre (mem_powerset.mp hx) hc hk)
  · intro x hx hc
    exact le_of_not_gt fun hk =>
      hn (exists_degree_of_rank_violation_fibre (mem_powerset.mp hx) hc hk)
  · intro t x hx y hy h₁ h₂ hne _ hv
    exact hn (exists_degree_of_mixed_violation_fibre (mem_powerset.mp hx) (mem_powerset.mp hy)
      h₁ h₂ hne hv)

/-- **Lemma 3 for the reduced circular complex.** Every exponent
failing a line test also leads a nonzero polynomial in the reduced
ideal, by inclusion of the fibre ideal. -/
theorem exists_degree_of_not_lineFace {d : NCoord (a+b+1) →₀ ℕ}
    (h : ¬LineFace (lineRank a b pos false) (lineRank a b pos true) (lineSupport pos d)) :
    ∃ f ∈ Zideal a b, f ≠ 0 ∧ (chainOrder (a+b+1)).degree f = d := by
  obtain ⟨f,hf,hn,he⟩ := exists_degree_of_not_lineFace_fibre h
  exact ⟨f, pivotFibre_le_Zideal a b hf, hn, he⟩

end SymFun.HookRibbon.Circular
