import StanleyConj.HookRibbonLargeLinkCompress

/-!
# The split case of the large link test

For Theorem 7 of GPT Astra 6.3, *Integral mixed differences for every hook
by a shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`,
§6, and *A Boolean interval partition of the residual circular complex*,
`residual_tour.md` at `559f43b`, §5 (unpublished), the complete tours give
a permutation between the two triples. Here we derive the orbit and sign
statements without any assumption on the exterior cyclic order.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset

variable {p a b D : ℕ} {T : Finset (Site p)}
  {d : Bool → ℕ → Bool × ℕ}

/-- A permutation of the two triples is obtained before any assumption
on planarity. Surjectivity follows from just one completed orbit. -/
theorem Hexagon.AllRepairs.bijective {r : Hexagon.Input → Hexagon.Input}
    (h : Hexagon.AllRepairs r) : Function.Bijective r := by
  obtain ⟨q,_,cy⟩ := h false 0
  apply (Finite.surjective_iff_bijective).mp
  intro u
  obtain ⟨m,hm⟩ := cy (Hexagon.step r q u) u
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at hm
  exact ⟨_,hm⟩

/-- The common first return for a split large link, with a bijection
between opposite triples. The orbit and sign theorems in `ReturnData`
apply to every completion. -/
structure SplitReturn (X : Finset (Finset (Site p))) (T : Finset (Site p))
    (d : Bool → ℕ → Bool × ℕ) extends ReturnData X T d where
  between : ∀ u, (toReturnData.exterior u).1 ≠ u.1
  bijective : Function.Bijective toReturnData.exterior

/-- The slot criteria, purity and opposite signs suffice to construct
the six-name first return for any split large link. -/
theorem split_return {M : Machine (Site p) State}
    (rule : CircuitRule p a b d) (pure : ∀ F ∈ pairedFacets p a b, F.card = D)
    (opp : M.Opposite (pairedFacets p a b))
    (ht : T.card + 2 = D) (hi : Interior (pairedFacets p a b) T)
    (hv : 5 ≤ (vertices (pairedFacets p a b) T).card) (sp : Split (pairedFacets p a b) T) :
    Nonempty (SplitReturn (pairedFacets p a b) T d) := by
  obtain ⟨B⟩ := sp.triangles (a := a) (b := b) (fun _ h => paired_line h)
    pure ht (card_pos.mp (by omega))
  obtain ⟨A⟩ := returnData_exists B (B.onto pure ht hi opp hv) pure ht rule.2
  have all := A.all_repairs pure ht rule.2
  exact ⟨⟨A, Hexagon.between all, all.bijective⟩⟩

/-- The compression exists in every ordinary rank. -/
theorem ordinary_split_return {T : Finset (Site (a+b+1))}
    (ht : T.card + 2 = (a+b+1)^2 - 1) (hi : Interior (circularFacets a b) T)
    (hv : 5 ≤ (vertices (circularFacets a b) T).card) (sp : Split (circularFacets a b) T) :
    Nonempty (SplitReturn (circularFacets a b) T (connect a b)) :=
  split_return (circuitRule a b) (fun _ h => card_facet h) (opposite_holds a b) ht hi hv sp

/-- The compression exists in every positive residual rank. -/
theorem residual_split_return {T : Finset (Site (a+b))} (ha : 0 < a) (hb : 0 < b)
    (ht : T.card + 2 = (a+b)^2) (hi : Interior (residualFacets a b) T)
    (hv : 5 ≤ (vertices (residualFacets a b) T).card) (sp : Split (residualFacets a b) T) :
    Nonempty (SplitReturn (residualFacets a b) T (residualConnect a b)) :=
  split_return (Residual.circuitRule ha hb) (fun _ h => residual_card h)
    (Residual.opposite_holds ha hb) ht hi hv sp

/-- The ordinary split presentation from reversal on the compressed
exterior. No additional sign or circuit input is needed. -/
theorem ordinary_twoDisks {T : Finset (Site (a+b+1))}
    (A : SplitReturn (circularFacets a b) T (connect a b))
    (order : ∃ k, A.exterior = Hexagon.reflect k) :
    Nonempty (TwoDisks (grid a b) (circularFacets a b) T) :=
  A.twoDisks (ordinary_machine a b) (circuitRule a b).2 (fun _ => order)

/-- The residual split presentation from reversal on the compressed
exterior. The same test includes a matched extra pair. -/
theorem residual_twoDisks {T : Finset (Site (a+b))} (ha : 0 < a) (hb : 0 < b)
    (A : SplitReturn (residualFacets a b) T (residualConnect a b))
    (order : ∃ k, A.exterior = Hexagon.reflect k) :
    Nonempty (TwoDisks (residualGrid a b) (residualFacets a b) T) :=
  A.twoDisks (residual_machine ha) (Residual.circuitRule ha hb).2 (fun _ => order)

/-- No large residual link exists at an endpoint rank. -/
theorem residual_no_large_of_zero {T : Finset (Site (a+b))} (hz : a = 0 ∨ b = 0)
    (ht : T.card + 2 = (a+b)^2) (hi : Interior (residualFacets a b) T)
    (hv : 5 ≤ (vertices (residualFacets a b) T).card) : False := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (vertices (residualFacets a b) T).card by omega)
  obtain ⟨y,hy⟩ := partner (fun _ h => residual_card h) ht hx
  obtain ⟨z,ne,hz'⟩ := hy.alternative (fun _ h => residual_card h) hi
  have eq := (residual_eq_allowed hz hy.2.2.2).trans (residual_eq_allowed hz hz'.2.2.2).symm
  have m := mem_insert_self y (insert x T)
  rw [eq] at m
  simp [ne, hy.1.symm, hy.2.2.1] at m

end SymFun.HookRibbon.Circular.Tours.LargeLink
