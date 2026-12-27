import StanleyConj.HookRibbonConnectedVisible

/-!
# Transversals and interval bounds in the circle model

The unpublished `shelling.md` at `787214f`, §2, definitions and Lemma D1,
describes a positroid by its cyclic interval basis test. We take that
combinatorial characterization as the input, with no appeal to a
realization by minors. We prove the translation from testing bases to
counting blocks. No property of the geometric realization is used.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A B I : Finset ℕ} {x : ℕ → ℕ} {k : ℕ} {R : Finset ℕ → ℕ}

/-- A cyclic interval is a gap in the chosen order or the complement of a gap. -/
def Cyclic (A I : Finset ℕ) : Prop := I ⊆ A ∧ (Gap A I ∨ Gap A (A \ I))

/-- Monotonicity and submodularity of the rank on the ambient set of points. -/
structure Rank (R : Finset ℕ → ℕ) : Prop where
  /-- Including more points does not lower rank. -/
  mono : ∀ ⦃S T⦄, S ⊆ T → R S ≤ R T
  /-- The sum of ranks bounds the ranks of the union and intersection. -/
  sub : ∀ S T, R (S ∪ T) + R (S ∩ T) ≤ R S + R T

/-- The cyclic interval basis test, the positroid hypothesis in rank k.
A k-set meeting each cyclic interval within its rank has full rank. -/
def BasisTest (A : Finset ℕ) (k : ℕ) (R : Finset ℕ → ℕ) : Prop :=
  ∀ B, B ⊆ A → B.card = k → (∀ I, Cyclic A I → (B ∩ I).card ≤ R I) → k ≤ R B

/-- One representative per block. Equality of the image and the cardinality
condition give surjectivity and injectivity on the set of representatives. -/
def Transversal (A : Finset ℕ) (x : ℕ → ℕ) (B : Finset ℕ) : Prop :=
  B ⊆ A ∧ B.image x = A.image x ∧ Set.InjOn x ↑B

/-- A noncrossing partition into k blocks whose block counts on every
subset are bounded by rank. This is the family defined by transversals
when R is a matroid rank of rank k. -/
def Family (A : Finset ℕ) (k : ℕ) (R : Finset ℕ → ℕ) (x : ℕ → ℕ) : Prop :=
  NC A x ∧ count x A = k ∧ ∀ I, I ⊆ A → count x I ≤ R I

/-- The cyclic interval form of the same membership test. -/
def IntervalFamily (A : Finset ℕ) (k : ℕ) (R : Finset ℕ → ℕ) (x : ℕ → ℕ) : Prop :=
  NC A x ∧ count x A = k ∧ ∀ I, Cyclic A I → count x I ≤ R I

/-- Every transversal has size equal to the number of blocks. -/
theorem Transversal.card (h : Transversal A x B) : B.card = count x A := by
  rw [count, ← h.2.1, card_image_of_injOn h.2.2]

/-- Each representative in I accounts for a distinct block meeting I. -/
theorem Transversal.le (h : Transversal A x B) (I : Finset ℕ) :
    (B ∩ I).card ≤ count x I := by
  have hin : Set.InjOn x ↑(B ∩ I) := h.2.2.mono (by simp)
  rw [← card_image_of_injOn hin]
  exact card_le_card (image_mono x inter_subset_right)

/-- Choose the representative in I for every block meeting I. -/
theorem exists_transversal (x : ℕ → ℕ) (hi : I ⊆ A) :
    ∃ B, Transversal A x B ∧ count x I ≤ (B ∩ I).card := by
  classical
  have ex (z : ℕ) : ∃ u, z ∈ A.image x → u ∈ A ∧ x u = z ∧ (z ∈ I.image x → u ∈ I) := by
    by_cases h : z ∈ I.image x
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact ⟨u,fun _ => ⟨hi hu,rfl,fun _ => hu⟩⟩
    by_cases g : z ∈ A.image x
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp g
      exact ⟨u,fun _ => ⟨hu,rfl,fun hz => (h hz).elim⟩⟩
    exact ⟨0,fun hz => (g hz).elim⟩
  choose f hf using ex
  let B := (A.image x).image f
  have sub : B ⊆ A := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (hf z hz).1
  have mem (z : ℕ) (hz : z ∈ A.image x) : f z ∈ B := mem_image_of_mem _ hz
  refine ⟨B, ⟨sub, Subset.antisymm (image_mono x sub) ?_, ?_⟩, ?_⟩
  · exact fun z hz => mem_image.mpr ⟨_,mem z hz,(hf z hz).2.1⟩
  · intro u hu v hv he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (show u ∈ B from hu)
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (show v ∈ B from hv)
    rw [(hf s hs).2.1,(hf t ht).2.1] at he
    rw [he]
  · refine le_trans (b := ((B ∩ I).image x).card) (card_le_card ?_) card_image_le
    intro z hz
    have h : z ∈ A.image x := (show I.image x ⊆ A.image x from image_mono x hi) hz
    exact mem_image.mpr ⟨_,mem_inter.mpr ⟨mem z h,(hf z h).2.2 hz⟩,(hf z h).2.1⟩

/-- Rank bounds on arbitrary block counts are exactly the corresponding
bounds for every transversal. -/
theorem family_iff_transversals :
    Family A k R x ↔ NC A x ∧ count x A = k ∧
      ∀ B, Transversal A x B → ∀ I, I ⊆ A → (B ∩ I).card ≤ R I := by
  constructor
  · rintro ⟨hn,hk,h⟩
    exact ⟨hn,hk,fun B hb I hi => (hb.le I).trans (h I hi)⟩
  · rintro ⟨hn,hk,h⟩
    refine ⟨hn,hk,fun I hi => ?_⟩
    obtain ⟨B,hb,he⟩ := exists_transversal x hi
    exact he.trans (h B hb I hi)

/-- Each extra point contributes at most one to rank. -/
def UnitRank (R : Finset ℕ → ℕ) : Prop :=
  ∀ I B, R B ≤ R I + (B \ I).card

/-- For a rank satisfying the unit bound the family condition means exactly
that every transversal is a full-rank k-set. -/
theorem family_iff_bases (hr : UnitRank R) :
    Family A k R x ↔ NC A x ∧ count x A = k ∧
      ∀ B, Transversal A x B → k ≤ R B := by
  rw [family_iff_transversals]
  constructor
  · rintro ⟨hn,hk,h⟩
    refine ⟨hn,hk,fun B hb => ?_⟩
    simpa [hb.card, hk] using h B hb B hb.1
  · rintro ⟨hn,hk,h⟩
    refine ⟨hn,hk,fun B hb I _ => ?_⟩
    have := h B hb
    have := hr I B
    have := hb.card
    have := card_sdiff_add_card_inter B I
    omega

/-- For the cyclic interval basis test, testing only intervals suffices. -/
theorem family_iff_intervals (hr : UnitRank R) (ht : BasisTest A k R) :
    Family A k R x ↔ IntervalFamily A k R x := by
  refine ⟨fun h => ⟨h.1,h.2.1,fun I hi => h.2.2 I hi.1⟩, ?_⟩
  rintro ⟨hn,hk,h⟩
  refine (family_iff_bases hr).mpr ⟨hn,hk,fun B hb => ?_⟩
  exact ht B hb.1 (hb.card.trans hk) (fun I hi => (hb.le I).trans (h I hi))

end SymFun.HookRibbon.Circle
