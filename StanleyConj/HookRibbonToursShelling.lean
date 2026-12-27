import StanleyConj.HookRibbonToursGrid
import StanleyConj.HookRibbonToursLinks

/-!
# Local sinks in the ordinary circular complex

We specialize the tour order to `circularFacets a b` for `p = a+b+1`.
The source is GPT Astra 6.3, *Integral mixed differences for every hook by
a shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`, §§1,
3, 4, 6 and 7 (unpublished).

The reduction has five hypotheses. Each is stated here as a proposition or
in `HookRibbonCircular`, and each is proved for all ranks in a later module:

* connectivity over every face, `circularConnected_holds`
  (`HookRibbonCommonConnectivity`);
* the slots at a facet form a circuit, `facetCircuits_holds`
  (`HookRibbonToursCircuits`);
* the two completions of a ridge compare a common entry in opposite
  positions, `ridgeEntries_holds` (`HookRibbonToursRidgeEntries`);
* the positive contacts of a facet form an interior face,
  `interiorContacts_holds` (`HookRibbonToursInteriority`);
* the sign test on interior links with at least five vertices,
  `largeLinkSigns_holds` (`HookRibbonShortestLine`).

The shelling without hypotheses is `circularShelling_holds` in
`HookRibbonIntervalPartitions`.
-/

namespace SymFun.HookRibbon.Circular

open Finset Shelling

namespace Tours

variable {a b n : ℕ}
variable {F G T : Finset (Site (a+b+1))}

/-- The slots at every facet form a circuit, as asserted after the list of
paths in §3. Proved as `facetCircuits_holds` from the fixed blank and open
path statements of §1 and §3. -/
def FacetCircuits (a b : ℕ) : Prop :=
  ∀ F ∈ circularFacets a b, SlotCircuit a b F

/-- Two repairs compare a common entry of the ridge word in opposite
positions. Theorem 2 uses reducedness for one label and the crossing
triangle table for two labels. -/
def RidgeEntries (a b : ℕ) : Prop :=
  ∀ F ∈ circularFacets a b, ∀ G ∈ circularFacets a b, ∀ x ∈ F, ∀ y ∈ G, x ≠ y →
    F.erase x = G.erase y → ∃ c, entry (F.erase x) x c = entry (F.erase x) y (!c)

/-- The first assertion of Theorem 3. The face of positive contacts lies
in no boundary ridge. -/
def InteriorContacts (a b : ℕ) : Prop :=
  (grid a b).PositiveInterior (circularFacets a b)

/-- The part of the sign test in Theorem 7 that the small link argument does
not cover. The test concerns only faces two sites short of a facet that are
interior and whose links have at least five vertices. Proved as
`largeLinkSigns_holds`. -/
def LargeLinkSigns (a b : ℕ) : Prop :=
  ∀ T : Finset (Site (a+b+1)), T.card + 2 = (a+b+1)^2 - 1 →
    Interior (circularFacets a b) T → 5 ≤ (vertices (circularFacets a b) T).card →
    ∀ F ∈ circularFacets a b, ∀ G ∈ circularFacets a b,
      (grid a b).PositiveOver T F → (grid a b).PositiveOver T G → F = G

/-- The two completions of a shared ridge change only one line. This follows
from the number of sites on the first line alone. -/
theorem side_eq_of_shared (hf : F ∈ circularFacets a b) (hg : G ∈ circularFacets a b)
    {x y : Site (a+b+1)} (hx : x ∈ F) (hy : y ∈ G) (he : F.erase x = G.erase y) :
    side x = side y := by
  let P := fun u : Site (a+b+1) => side u = false
  have count (H : Finset (Site (a+b+1))) (h : H ∈ circularFacets a b) :
      (H.filter P).card = (a+b+1).choose 2 + a := by
    obtain ⟨L,R,hl,-,rfl⟩ := exists_of_mem_circularFacets h
    have eq : (L.disjSum R).filter P = L.map Function.Embedding.inl := by
      ext u
      rw [mem_filter]
      cases u <;> simp [P,side]
    rw [eq,card_map,hl]
  have cnt (H : Finset (Site (a+b+1))) (h : H ∈ circularFacets a b) {u} (hu : u ∈ H) :
      ((H.erase u).filter P).card + (if side u then 0 else 1) = (a+b+1).choose 2 + a := by
    rw [filter_erase, ← count _ h]
    cases hu' : side u
    · have hm : u ∈ H.filter P := mem_filter.mpr ⟨hu,hu'⟩
      have := card_pos.mpr (show (H.filter P).Nonempty from ⟨u,hm⟩)
      rw [card_erase_of_mem hm]
      simp
      omega
    · have hm : u ∉ H.filter P := by simp [P,hu']
      simp [erase_eq_of_notMem hm]
  have e := (cnt F hf hx).trans (cnt G hg hy).symm
  rw [he] at e
  cases hx' : side x <;> cases hy' : side y <;> simp [hx',hy'] at e ⊢

/-- The closed slot circuits give an injective enumeration in the order
of §3, including when the set of facets is empty. -/
theorem exists_tour_order (hc : FacetCircuits a b) :
    ∃ (n : ℕ) (f : Fin n → Finset (Site (a+b+1))),
      univ.image f = circularFacets a b ∧ StrictMono ((grid a b).key ∘ f) :=
  (grid a b).exists_order fun F h => complete_of_slotCircuit (hc F h)

/-- The opposite sign assertion in Theorem 2 follows from the two
combinatorial inputs on entries and slot circuits. -/
theorem opposite_of_entries (hc : FacetCircuits a b) (he : RidgeEntries a b) :
    (grid a b).Opposite (circularFacets a b) := by
  intro F hf G hg x hx y hy ne e
  exact opposite_signs_of_entry (hc F hf) (hc G hg) hx hy e ne
    (side_eq_of_shared hf hg hx hy e) (he F hf G hg x hx y hy ne e)

variable {f : Fin n → Finset (Site (a+b+1))}

/-- A shelling is not assumed here. For the tour order the restriction
set is exactly the negative contacts under the stated grid hypotheses. -/
theorem restriction_tour_iff (hc : FacetCircuits a b) (he : RidgeEntries a b)
    (hi : InteriorContacts a b) (hf : univ.image f = circularFacets a b)
    (ho : StrictMono ((grid a b).key ∘ f)) (k : Fin n) (x : Site (a+b+1)) :
    x ∈ restriction f k ↔ x ∈ f k ∧ (grid a b).Negative (f k) x :=
  Machine.restriction_iff hf ho (fun _ h => card_facet h) (opposite_of_entries hc he) hi k x

/-- Lift a path of actual facets to indices in any injective enumeration. -/
theorem adj_path (conn : CircularConnected a b) (hf : univ.image f = circularFacets a b)
    (inj : Function.Injective f) {i j : Fin n} (si : T ⊆ f i) (sj : T ⊆ f j) :
    Relation.ReflTransGen (AdjOver f T) i j := by
  have mem (k : Fin n) : f k ∈ circularFacets a b := hf ▸ mem_image_of_mem f (mem_univ k)
  have lift : ∀ H, Relation.ReflTransGen (FacetAdj a b T) (f i) H →
      ∀ k, f k = H → Relation.ReflTransGen (AdjOver f T) i k := by
    intro H p
    induction p with
    | refl =>
      intro k e
      obtain rfl := inj e
      exact .refl
    | @tail H H' _ adj ih =>
      rintro k rfl
      obtain ⟨hH, -, ne, sub, sub', card⟩ := adj
      rw [← hf] at hH
      obtain ⟨l, -, rfl⟩ := mem_image.mp hH
      exact (ih l rfl).tail ⟨fun h => ne (congrArg f h),sub,sub',card⟩
  exact lift _ (conn T _ _ (mem i) (mem j) si sj) j rfl

/-- **Corollary 4**, for a face contained in a boundary ridge. This uses
connectivity, the two ridge inputs, and interiority. No cycle case of
Theorem 7 is required. -/
theorem sinks_eq_of_boundary (conn : CircularConnected a b) (hc : FacetCircuits a b)
    (he : RidgeEntries a b) (hi : InteriorContacts a b) (hf : univ.image f = circularFacets a b)
    (ho : StrictMono ((grid a b).key ∘ f)) (ht : T.card + 2 = (a+b+1)^2 - 1)
    (hb : ¬ Interior (circularFacets a b) T)
    {i j : Fin n} (si : IsSinkOver f T i) (sj : IsSinkOver f T j) : i = j := by
  have inj : Function.Injective f := fun _ _ e => ho.injective (congrArg (grid a b).key e)
  have mem (k : Fin n) : f k ∈ circularFacets a b := hf ▸ mem_image_of_mem f (mem_univ k)
  exact Machine.sinks_eq_of_step_unique (fun k => card_facet (mem k))
    (Machine.step_unique_of_boundary hf inj (fun _ h => card_facet h)
      (opposite_of_entries hc he) hi (restriction_tour_iff hc he hi hf ho) ht hb)
    si sj (adj_path conn hf inj si.1 sj.1)

end Tours

open Tours

/-- **Local sinks for the ordinary circular complex**, conditional on
connectivity, the slot circuits, the common entry at each shared ridge,
interiority of the positive contacts, and the sign test on interior
links with at least five vertices. The order is constructed from the two
joined grids. The module header lists the proofs of the five hypotheses. -/
theorem circularLocalSinks_of_tours {a b : ℕ} (conn : CircularConnected a b)
    (hc : FacetCircuits a b) (he : RidgeEntries a b) (hi : InteriorContacts a b)
    (hl : LargeLinkSigns a b) : CircularLocalSinks a b := by
  obtain ⟨n,f,hf,ho⟩ := exists_tour_order hc
  have inj : Function.Injective f := fun _ _ e => ho.injective (congrArg (grid a b).key e)
  have mem (k : Fin n) : f k ∈ circularFacets a b := hf ▸ mem_image_of_mem f (mem_univ k)
  refine ⟨n, f, hf, inj, ?_⟩
  intro T ht i j si sj
  by_cases hint : Interior (circularFacets a b) T
  · rcases le_or_gt 5 (vertices (circularFacets a b) T).card with large | small
    · have h := Machine.isSinkOver_iff (restriction_tour_iff hc he hi hf ho)
      exact inj (hl T ht hint large _ (mem i) _ (mem j) ((h i T).mp si) ((h j T).mp sj))
    · exact Machine.sinks_eq_of_small hf ho (fun k => card_facet (mem k)) ht hint
        (by omega) si sj
  · exact sinks_eq_of_boundary conn hc he hi hf ho ht hint si sj

/-- **Shelling assertion of Theorem 8** under the same five hypotheses as
`circularLocalSinks_of_tours`. The theorem without hypotheses is
`circularShelling_holds`. -/
theorem circularShelling_of_tours {a b : ℕ} (conn : CircularConnected a b)
    (hc : FacetCircuits a b) (he : RidgeEntries a b) (hi : InteriorContacts a b)
    (hl : LargeLinkSigns a b) : CircularShelling a b :=
  circularShelling_of_local conn (circularLocalSinks_of_tours conn hc he hi hl)

end SymFun.HookRibbon.Circular
