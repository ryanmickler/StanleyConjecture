import StanleyConj.HookRibbonToursLinks

/-!
# Ordinary circular shellings when one rank vanishes

This gives the end ranks of the shelling assertion in GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the circular
complex*, `mixed_hook_tours.md` at `6a9e64d`, Theorem 8 (unpublished).
The proof here works directly with `LineFace` and includes one component.
Each local site is allowed on at most one line. Consequently all facets
are codimension-one subsets of a common set, and any enumeration works.
-/

namespace SymFun.HookRibbon.Circular

open Finset Shelling

namespace Tours

variable {p a b : ℕ}

/-- A site of colour `c` by itself is a chain of colour `c`. -/
theorem singleton_chain (x : LSite p) : IsChain x.col {x} := by
  simp [IsChain]

/-- A site cannot occur on a line where its colour has rank zero. -/
theorem rank_pos_of_mem {S : Finset (LSite p)} (h : S ∈ supports p a b)
    {x : LSite p} (hx : x ∈ S) : 0 < (if x.col then b else a) := by
  have hs : ({x} : Finset (LSite p)) ∈ S.powerset :=
    mem_powerset.mpr (singleton_subset_iff.mpr hx)
  obtain ⟨-,ha,hb,-⟩ := mem_supports.mp h
  have hc := singleton_chain x
  cases he : x.col
  · rw [he] at hc
    have h := ha _ hs hc
    rw [card_singleton] at h
    exact h
  · rw [he] at hc
    have h := hb _ hs hc
    rw [card_singleton] at h
    exact h

/-- At an end rank, use the first line for colour zero if `b=0` and
for colour one if `a=0`. When both vanish the choice is immaterial. -/
def allowedLine (a : ℕ) (x : LSite p) : Site p :=
  if x.col = decide (a = 0) then .inl x else .inr x

/-- A single set with at most `p²` sites contains all facets at an end rank.
Compatibility of labels is unnecessary for this bound. -/
theorem subset_allowed (hz : a = 0 ∨ b = 0)
    {F : Finset (Site (a+b+1))} (hf : F ∈ circularFacets a b) :
    F ⊆ univ.image (allowedLine a) := by
  obtain ⟨⟨L,R⟩,h,rfl⟩ := mem_image.mp hf
  obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp h).1
  rintro (x | x) hx
  · have hp := rank_pos_of_mem hl (x := x) (by simpa using hx)
    refine mem_image.mpr ⟨x, mem_univ _, ?_⟩
    cases hcol : x.col <;> simp [allowedLine, hcol] at hp ⊢ <;> omega
  · have hp := rank_pos_of_mem hr (x := x) (by simpa using hx)
    refine mem_image.mpr ⟨x, mem_univ _, ?_⟩
    cases hcol : x.col <;> simp [allowedLine, hcol] at hp ⊢ <;> omega

/-- **Any two distinct facets share a ridge at an end rank.** The extra
site of one facet fills the only vacancy in the other. -/
theorem end_ridge (hz : a = 0 ∨ b = 0) {F G : Finset (Site (a+b+1))}
    (hf : F ∈ circularFacets a b) (hg : G ∈ circularFacets a b) (ne : F ≠ G) :
    (F ∩ G).card + 1 = G.card := by
  have hf' := card_facet hf
  have hg' := card_facet hg
  have ub : (F ∪ G).card ≤ (a+b+1)^2 := by
    apply (card_le_card (union_subset (subset_allowed hz hf) (subset_allowed hz hg))).trans
    exact card_image_le.trans (by rw [card_univ, card_lsite, sq])
  have lt : (F ∩ G).card < G.card := by
    by_contra! h
    have eq := eq_of_subset_of_card_le inter_subset_right h
    have sub : G ⊆ F := eq ▸ (inter_subset_left (s₁ := F) (s₂ := G))
    exact ne (eq_of_subset_of_card_le sub (by omega)).symm
  have := card_union_add_card_inter F G
  omega

/-- An injective enumeration of a finite set, without imposing an order. -/
theorem exists_enumeration {α : Type*} [DecidableEq α] (X : Finset α) :
    ∃ (n : ℕ) (f : Fin n → α), univ.image f = X ∧ Function.Injective f := by
  let e := (Fintype.equivFin X).symm
  refine ⟨_, fun k => (e k).val, ?_, fun i j h => e.injective (Subtype.ext h)⟩
  ext x
  constructor
  · intro h
    obtain ⟨k,-,rfl⟩ := mem_image.mp h
    exact (e k).property
  · intro hx
    obtain ⟨k,hk⟩ := e.surjective ⟨x,hx⟩
    exact mem_image.mpr ⟨k, mem_univ _, congrArg Subtype.val hk⟩

/-- At an end rank every injective order has at most one sink over
every face, because a later facet has an exchange to any earlier one. -/
theorem sinks_eq_of_end (hz : a = 0 ∨ b = 0) {n : ℕ}
    {f : Fin n → Finset (Site (a+b+1))} (hf : univ.image f = circularFacets a b)
    (inj : Function.Injective f) {T} {i j : Fin n}
    (si : IsSinkOver f T i) (sj : IsSinkOver f T j) : i = j := by
  have mem (k : Fin n) : f k ∈ circularFacets a b := hf ▸ mem_image_of_mem f (mem_univ k)
  have aux (k l : Fin n) (lt : k < l) (sk : IsSinkOver f T k) (sl : IsSinkOver f T l) :
      False := by
    have h := end_ridge hz (mem k) (mem l) (inj.ne lt.ne)
    exact sl.not_step (step_of_ridge (fun m => card_facet (mem m)) lt
      (subset_inter sk.1 sl.1) inter_subset_right inter_subset_left (h.trans (card_facet (mem l))))
  rcases lt_trichotomy i j with lt | e | gt
  · exact (aux i j lt si sj).elim
  · exact e
  · exact (aux j i gt sj si).elim

end Tours

/-- Connectivity over every face at either end rank, including `a=b=0`. -/
theorem circularConnected_of_zero {a b : ℕ} (hz : a = 0 ∨ b = 0) :
    CircularConnected a b := by
  intro T F G hf hg sf sg
  by_cases h : F = G
  · subst G
    exact .refl
  · exact .single ⟨hf,hg,h,sf,sg,Tours.end_ridge hz hf hg h⟩

/-- The local sink condition at both end ranks with no grid hypotheses. -/
theorem circularLocalSinks_of_zero {a b : ℕ} (hz : a = 0 ∨ b = 0) :
    CircularLocalSinks a b := by
  obtain ⟨n,f,hf,inj⟩ := Tours.exists_enumeration (circularFacets a b)
  exact ⟨n,f,hf,inj,fun _ _ _ _ => Tours.sinks_eq_of_end hz hf inj⟩

/-- **Ordinary circular shelling at either end rank**, for every number
of components, without a connectivity hypothesis. -/
theorem circularShelling_of_zero {a b : ℕ} (hz : a = 0 ∨ b = 0) :
    CircularShelling a b :=
  circularShelling_of_local (circularConnected_of_zero hz) (circularLocalSinks_of_zero hz)

end SymFun.HookRibbon.Circular
