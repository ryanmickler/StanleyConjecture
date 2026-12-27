import StanleyConj.HookRibbonExchangePrefix

/-!
# Every basis extending K passes the interval tests after exchange

In §4 of *A common complement from two rank tests*, unpublished
`common_complement.md` at `91c3699`, a greedy basis starting at i is
exchanged at i and j. We prove the cyclic tests for any basis containing
K. In the case disjoint from K, submodularity gives the strict slack
directly. For the other case the basis already contains the
complementary prefix. This step uses no positroid or representation
hypothesis.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A B I K : Finset ℕ} {R : Finset ℕ → ℕ} {j i : ℕ}

/-- No independent extension of K can contain the spanned point j. -/
theorem ShortDependence.excludes (h : ShortDependence A R j i K) (unit : UnitRank R)
    (kb : K ⊆ B) (ind : R B = B.card) : j ∉ B := by
  intro jb
  have := unit.inter_le ind (insert j K)
  rw [inter_eq_right.mpr (insert_subset jb kb),h.span,card_insert_of_notMem h.out] at this
  omega

/-- The exchange of i for j preserves the size of an independent extension. -/
theorem ShortDependence.exchange_card (h : ShortDependence A R j i K) (unit : UnitRank R)
    (kb : K ⊆ B) (ind : R B = B.card) : (insert j (B.erase i)).card = B.card := by
  rw [card_insert_of_notMem (fun e => h.excludes unit kb ind (mem_erase.mp e).2)]
  exact card_erase_add_one (kb h.first)

/-- If I contains j and is disjoint from K, every independent set
containing K has strict slack on I. Indeed, the intersection of I
with the dependence contains the nonloop j. The union contains both
K and the independent set's representatives in I. -/
theorem ShortDependence.slack (h : ShortDependence A R j i K)
    (r : Rank R) (unit : UnitRank R) (kb : K ⊆ B) (ind : R B = B.card)
    (hj : j ∈ I) (dis : Disjoint K I) : (B ∩ I).card < R I := by
  have le := unit.insert_le {j} i
  rw [pair_comm,h.pair_rank] at le
  have pos := r.mono (singleton_subset_iff.mpr
    (mem_inter.mpr ⟨mem_insert_self j K,hj⟩) : ({j} : Finset ℕ) ⊆ insert j K ∩ I)
  have sum := r.sub (insert j K) I
  rw [h.span] at sum
  have sub : K ∪ (B ∩ I) ⊆ B ∩ (insert j K ∪ I) :=
    subset_inter (union_subset kb inter_subset_left)
      (union_subset_union (subset_insert _ _) inter_subset_right)
  have bound := (card_le_card sub).trans (unit.inter_le ind _)
  rw [card_union_of_disjoint (dis.mono_right inter_subset_right)] at bound
  omega

/-- If the complement of I lies in K, the exchanged set still
contains the whole complement except possibly i. The rank of the
deletion of i controls its intersection with I. -/
theorem ShortDependence.of_compl_subset (h : ShortDependence A R j i K)
    (unit : UnitRank R) (kb : K ⊆ B) (ind : R B = B.card) (size : B.card = R A)
    (sub : A \ I ⊆ K) : (insert j (B.erase i) ∩ I).card ≤ R I := by
  have le := unit I (A.erase i)
  rw [h.erase_rank] at le
  have inc : (A.erase i) \ I ⊆ insert j (B.erase i) \ I := by
    intro x hx
    obtain ⟨xm,out⟩ := mem_sdiff.mp hx
    obtain ⟨ne,xa⟩ := mem_erase.mp xm
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr
      ⟨ne,kb (sub (mem_sdiff.mpr ⟨xa,out⟩))⟩),out⟩
  have := card_le_card inc
  have := card_sdiff_add_card_inter (insert j (B.erase i)) I
  have := h.exchange_card unit kb ind
  omega

/-- **Exchange up to the cyclic tests for arbitrary rank data.**
If B is a basis containing K, the set replacing i by j satisfies
every cyclic interval inequality of the same rank function. -/
theorem ShortDependence.exchange_tests (h : ShortDependence A R j i K)
    (r : Rank R) (unit : UnitRank R) (kb : K ⊆ B) (ind : R B = B.card)
    (size : B.card = R A) (I : Finset ℕ) (c : Cyclic A I) :
    (insert j (B.erase i) ∩ I).card ≤ R I := by
  have le := unit.inter_le ind I
  by_cases hj : j ∈ I
  · by_cases hi : i ∈ I
    · rw [insert_inter_of_mem hj,erase_inter]
      have := card_insert_le j ((B ∩ I).erase i)
      have := card_erase_add_one (mem_inter.mpr ⟨kb h.first,hi⟩)
      omega
    rcases h.nested c.compl (mem_sdiff.mpr ⟨h.step.right,hi⟩)
        (fun hj' => (mem_sdiff.mp hj').2 hj) with sub | sub
    · exact h.of_compl_subset unit kb ind size sub
    have lt := h.slack r unit kb ind hj (disjoint_left.mpr fun _ hx => (mem_sdiff.mp (sub hx)).2)
    rw [insert_inter_of_mem hj,erase_inter]
    have := card_insert_le j ((B ∩ I).erase i)
    have := card_erase_le (a := i) (s := B ∩ I)
    omega
  rw [insert_inter_of_notMem hj,erase_inter]
  exact card_erase_le.trans le

end SymFun.HookRibbon.Circle
