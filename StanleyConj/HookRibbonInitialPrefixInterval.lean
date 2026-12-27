import StanleyConj.HookRibbonInitialPrefixBoundary
import StanleyConj.HookRibbonInitialPrefixFit

/-!
# Boolean intervals of the prefix complex

Codex, `bdd_circular_heights.md` §4 (8), at 52e4bc7. The two completed
heights can be recovered from any member of their interval. In
particular we may index the intervals by their upper endpoints, without
enumerating arrays.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset

variable {p a b : ℕ} {S T : Finset (NCoord (a+b+1))}

open Classical in
/-- Select sites using separate source-target predicates on the blocks. -/
def prefixSites (p : ℕ) (P Q : ℕ → ℕ → Prop) : Finset (NCoord p) :=
  univ.filter fun c =>
    match c with
    | .A j i => P i.val j.val
    | .B j i => Q i.val j.val

/-- Both sides of the interval condition are checked block by block. -/
theorem prefixSites_between {R : Finset (NCoord p)} {P Q U V : ℕ → ℕ → Prop} :
    prefixSites p P Q ⊆ R ∧ R ⊆ prefixSites p U V ↔
    (∀ i j : Fin p, (P i.val j.val → NCoord.A j i ∈ R) ∧ (NCoord.A j i ∈ R → U i.val j.val)) ∧
    (∀ i j : Fin p, (Q i.val j.val → NCoord.B j i ∈ R) ∧ (NCoord.B j i ∈ R → V i.val j.val)) := by
  classical
  simp only [Finset.subset_iff,prefixSites,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨fun i j => ⟨@hl (.A j i),@hu (.A j i)⟩,fun i j => ⟨@hl (.B j i),@hu (.B j i)⟩⟩
  · rintro ⟨ha,hb⟩
    constructor
    · rintro (⟨j,i⟩|⟨j,i⟩)
      · exact (ha i j).1
      · exact (hb i j).1
    · rintro (⟨j,i⟩|⟨j,i⟩)
      · exact (ha i j).2
      · exact (hb i j).2

/-- All permitted sites for the two completed heights. -/
def prefixTop (a b : ℕ) (S : Finset (NCoord (a+b+1))) :=
  prefixSites (a+b+1) (permittedSite (firstGrid a b S)) (permittedSite (secondGrid a b S))

/-- The sites required to produce these completed heights. -/
def prefixBottom (a b : ℕ) (S : Finset (NCoord (a+b+1))) :=
  prefixSites (a+b+1) (requiredSite (firstGrid a b S) (firstFloor a b))
    (requiredSite (secondGrid a b S) (secondFloor a b S))

/-- Each support passes the local tests for its own completion. -/
theorem prefix_between (a b : ℕ) (S : Finset (NCoord (a+b+1))) :
    prefixBottom a b S ⊆ S ∧ S ⊆ prefixTop a b S := by
  apply prefixSites_between.mpr
  exact ⟨blockFits_max false S (fun _ _ hi hj => prefixFloor_diag _ _ hi hj),
    blockFits_max true S (fun _ _ hi hj => prefixFloor_diag _ _ hi hj)⟩

/-- Knowledge of the first grid on the closed square determines the second floor there. -/
theorem secondFloor_eq (h : ∀ i j, i ≤ a+b+1 → j ≤ a+b+1 →
    firstGrid a b S i j = firstGrid a b T i j)
    (i j : ℕ) (hi : i ≤ a+b+1) (hj : j ≤ a+b+1) :
    secondFloor a b S i j = secondFloor a b T i j := by
  unfold secondFloor prefixFloor
  split
  · simp only [prefixComplement,h (a+b+1) (i+(a+b+1-j)) le_rfl (by omega)]
  · simp only [prefixComplement,h (j+(a+b+1-i)) (a+b+1) (by omega) le_rfl]

/-- Every support in the interval reconstructs both completed heights. -/
theorem PrefixFace.recover (h : PrefixFace a b S)
    (ht : prefixBottom a b S ⊆ T ∧ T ⊆ prefixTop a b S) :
    (∀ i j, i ≤ a+b+1 → j ≤ a+b+1 → firstGrid a b S i j = firstGrid a b T i j) ∧
    (∀ i j, i ≤ a+b+1 → j ≤ a+b+1 → secondGrid a b S i j = secondGrid a b T i j) := by
  obtain ⟨ha,hb⟩ := prefixSites_between.mp ht
  have hf : BlockFits false T (firstGrid a b S) (firstFloor a b) := ha
  have hg : BlockFits true T (secondGrid a b S) (secondFloor a b S) := hb
  have he : ∀ i j, i ≤ a+b+1 → j ≤ a+b+1 → firstGrid a b S i j = firstGrid a b T i j :=
    hf.eq (firstGrid_grid a b S)
      (prefixFloor_grid (prefixBase_path a b) (prefixBase_path a b) rfl)
      (fun _ _ hi hj => prefixFloor_diag _ _ hi hj) (fun _ _ _ _ => le_max_right _ _)
  refine ⟨he,fun i j hi hj => ?_⟩
  rw [hg.eq h.second_grid h.secondFloor_grid (fun _ _ hk hl => prefixFloor_diag _ _ hk hl)
    (fun _ _ _ _ => le_max_right _ _) i j hi hj, secondFloor_eq he i j hi hj]
  rfl

/-- Prefix inequalities hold throughout the interval. -/
theorem PrefixFace.of_between (h : PrefixFace a b S)
    (ht : prefixBottom a b S ⊆ T ∧ T ⊆ prefixTop a b S) : PrefixFace a b T := by
  obtain ⟨ha,hb⟩ := h.recover ht
  have h₁ (i j : ℕ) (hi : i ≤ a+b+1) (hj : j ≤ a+b+1) :
      blockHeight false T i j ≤ firstGrid a b S i j := by
    rw [ha i j hi hj]
    exact le_max_left _ _
  have h₂ (i j : ℕ) (hi : i ≤ a+b+1) (hj : j ≤ a+b+1) :
      blockHeight true T i j ≤ secondGrid a b S i j := by
    rw [hb i j hi hj]
    exact le_max_left _ _
  refine ⟨(h₁ _ _ le_rfl le_rfl).trans h.corners.1.le,
    (h₂ _ _ le_rfl le_rfl).trans h.corners.2.le,?_,?_⟩
  · intro k _ hk
    exact (Nat.add_le_add (h₁ _ _ le_rfl hk.le) (h₂ _ _ hk.le le_rfl)).trans (h.edges hk).2.le
  · intro k _ hk
    exact (Nat.add_le_add (h₁ _ _ hk.le le_rfl) (h₂ _ _ le_rfl hk.le)).trans (h.edges hk).1.le

/-- Recovering the two grids also recovers their required and permitted sites. -/
theorem PrefixFace.endpoints (h : PrefixFace a b S)
    (ht : prefixBottom a b S ⊆ T ∧ T ⊆ prefixTop a b S) :
    prefixBottom a b S = prefixBottom a b T ∧ prefixTop a b S = prefixTop a b T := by
  classical
  obtain ⟨ha,hb⟩ := h.recover ht
  have hz := secondFloor_eq ha
  constructor
  · ext c
    cases c with
    | A j i =>
      unfold prefixBottom prefixSites
      rw [mem_filter,mem_filter]
      simp only [requiredSite,
        ha i (j.val+1) i.isLt.le j.isLt,ha (i.val+1) j i.isLt j.isLt.le,
        ha (i.val+1) (j.val+1) i.isLt j.isLt]
    | B j i =>
      unfold prefixBottom prefixSites
      rw [mem_filter,mem_filter]
      simp only [requiredSite,
        hb i (j.val+1) i.isLt.le j.isLt,hb (i.val+1) j i.isLt j.isLt.le,
        hb (i.val+1) (j.val+1) i.isLt j.isLt,hz (i.val+1) (j.val+1) i.isLt j.isLt]
  · ext c
    cases c with
    | A j i =>
      unfold prefixTop prefixSites
      rw [mem_filter,mem_filter]
      simp only [permittedSite,
        ha (i.val+1) (j.val+1) i.isLt j.isLt,ha i j i.isLt.le j.isLt.le]
    | B j i =>
      unfold prefixTop prefixSites
      rw [mem_filter,mem_filter]
      simp only [permittedSite,
        hb (i.val+1) (j.val+1) i.isLt j.isLt,hb i j i.isLt.le j.isLt.le]

/-- Both endpoints are ordered by inclusion. -/
theorem prefixBottom_subset_top (a b : ℕ) (S : Finset (NCoord (a+b+1))) :
    prefixBottom a b S ⊆ prefixTop a b S :=
  (prefix_between a b S).1.trans (prefix_between a b S).2

/-- **Interval decomposition (8).** Two prefix faces lie in the same
interval exactly when their upper endpoints agree. -/
theorem PrefixFace.interval_iff (h : PrefixFace a b S) :
    prefixBottom a b S ⊆ T ∧ T ⊆ prefixTop a b S ↔
      PrefixFace a b T ∧ prefixTop a b T = prefixTop a b S := by
  constructor
  · intro ht
    exact ⟨h.of_between ht,(h.endpoints ht).2.symm⟩
  · rintro ⟨ht,he⟩
    have hs' := (h.endpoints ⟨prefixBottom_subset_top a b S,Subset.refl _⟩).1
    have ht' := (ht.endpoints ⟨prefixBottom_subset_top a b T,Subset.refl _⟩).1
    rw [he] at ht'
    rw [hs'.trans ht'.symm,← he]
    exact prefix_between a b T

/-- Distinct upper endpoints index disjoint intervals of prefix supports. -/
def prefixFacets (a b : ℕ) := (prefixFaces a b).image (prefixTop a b)

/-- Every interval representative is itself a prefix support with that upper endpoint. -/
theorem mem_prefixFacets : S ∈ prefixFacets a b ↔ PrefixFace a b S ∧ prefixTop a b S = S := by
  constructor
  · intro hs
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
    exact (mem_prefixFaces.mp ht).interval_iff.mp ⟨prefixBottom_subset_top a b T,Subset.refl _⟩
  · rintro ⟨hs,he⟩
    exact mem_image.mpr ⟨S,mem_prefixFaces.mpr hs,he⟩

end SymFun.HookRibbon.Circular
