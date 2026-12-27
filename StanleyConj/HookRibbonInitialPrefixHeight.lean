import StanleyConj.HookRibbonInitialChain

/-!
# Strict-chain heights on the two squares

Codex, `bdd_circular_heights.md` §1 (2), at 52e4bc7. `blockHeight` uses
the source and target indexing of `lineEntry true`. `squareHeight`
converts this to rows and columns of U = A and V = Bᵀ. In Lean the
prefix of length `n` consists of the indices with value strictly less
than `n`.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset

variable {p k l i j : ℕ} {S : Finset (NCoord p)} {t : Bool}

/-- A strict chain in the first `i` sources and first `j` targets of
a full block. The two lists are increasing independently. -/
def BlockChain (t : Bool) (S : Finset (NCoord p)) (i j k : ℕ) : Prop :=
  ∃ s r : Fin k → Fin p, StrictMono s ∧ StrictMono r ∧
    (∀ z, (s z).val < i) ∧ (∀ z, (r z).val < j) ∧
    ∀ z, lineEntry true t (s z) (r z) ∈ S

/-- An empty chain fits in every rectangle. -/
theorem blockChain_zero (t : Bool) (S : Finset (NCoord p)) (i j : ℕ) :
    BlockChain t S i j 0 :=
  ⟨Fin.elim0, Fin.elim0, fun z => Fin.elim0 z, fun z => Fin.elim0 z,
    fun z => Fin.elim0 z,fun z => Fin.elim0 z,fun z => Fin.elim0 z⟩

/-- No chain uses more indices than the size of the block. -/
theorem BlockChain.le_size (h : BlockChain t S i j k) : k ≤ p := by
  obtain ⟨s,_,hs,_⟩ := h
  simpa using Fintype.card_le_of_injective s hs.injective

open Classical in
/-- Longest strict chain in the source-target rectangle. -/
def blockHeight (t : Bool) (S : Finset (NCoord p)) (i j : ℕ) :=
  Nat.findGreatest (BlockChain t S i j) p

/-- The maximum in the definition of height is attained. -/
theorem blockHeight_chain (t : Bool) (S : Finset (NCoord p)) (i j : ℕ) :
    BlockChain t S i j (blockHeight t S i j) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le p) (blockChain_zero t S i j)

/-- A chain witnesses the corresponding lower bound on height. -/
theorem BlockChain.le_height (h : BlockChain t S i j k) : k ≤ blockHeight t S i j := by
  classical
  exact Nat.le_findGreatest h.le_size h

/-- Heights in the row and column indexing of the two arrays.
For U the rows are targets, while for V they are sources. -/
def squareHeight (t : Bool) (S : Finset (NCoord p)) (i j : ℕ) : ℕ :=
  if t then blockHeight true S i j else blockHeight false S j i

/-- The two rank and two families of prefix inequalities (2).
Including prefix lengths zero and `p` is redundant. -/
def PrefixFace (a b : ℕ) (S : Finset (NCoord (a+b+1))) : Prop :=
  let p := a+b+1
  squareHeight false S p p ≤ a ∧ squareHeight true S p p ≤ b ∧
  (∀ n, 0 < n → n < p → squareHeight false S n p + squareHeight true S n p ≤ n) ∧
  (∀ n, 0 < n → n < p → squareHeight false S p n + squareHeight true S p n ≤ n)

open Classical in
/-- Family of full-square supports passing all the prefix tests. -/
def prefixFaces (a b : ℕ) : Finset (Finset (NCoord (a+b+1))) :=
  univ.filter (PrefixFace a b)

/-- Membership uses precisely the inequalities of the heights note. -/
theorem mem_prefixFaces {a b : ℕ} {T : Finset (NCoord (a+b+1))} :
    T ∈ prefixFaces a b ↔ PrefixFace a b T := by
  classical
  simp [prefixFaces]

/-- A diagonal with strictly increasing sources uses distinct variables. -/
theorem entry_injective (t : Bool) {s : Fin k → Fin p} (hs : StrictMono s) (r : Fin k → Fin p) :
    Function.Injective (fun z => lineEntry true t (s z) (r z)) := by
  intro z w h
  apply hs.injective
  cases t <;> simp [lineEntry] at h <;> exact h.2

/-- A list of distinct variables in the support gives an exponent
dividing the prescribed monomial. -/
theorem entryExponent_le {d : NCoord p →₀ ℕ} {s r : Fin k → Fin p} (hs : StrictMono s)
    (h : ∀ z, lineEntry true t (s z) (r z) ∈ d.support) :
    entryExponent true t s r ≤ d := by
  intro c
  rw [entryExponent,Finsupp.finsetSum_apply]
  by_cases he : ∃ i, lineEntry true t (s i) (r i) = c
  · obtain ⟨i,rfl⟩ := he
    rw [sum_eq_single i, Finsupp.single_eq_same]
    · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (h i))
    · exact fun j _ hj => Finsupp.single_eq_of_ne ((entry_injective t hs r).ne hj.symm)
    · exact fun hn => (hn (mem_univ _)).elim
  · push Not at he
    rw [sum_eq_zero (fun i _ => Finsupp.single_eq_of_ne (he i).symm)]
    exact Nat.zero_le _

/-- Opposite blocks have disjoint coordinates, so divisibility by
each diagonal implies divisibility by their product. -/
theorem opposite_entryExponent_le {d : NCoord p →₀ ℕ} {s r : Fin k → Fin p} {u v : Fin l → Fin p}
    (h₁ : entryExponent true t s r ≤ d) (h₂ : entryExponent true (!t) u v ≤ d) :
    entryExponent true t s r + entryExponent true (!t) u v ≤ d := by
  intro c
  rw [Finsupp.add_apply]
  by_cases hc : c ∈ (entryExponent true t s r).support
  · have hn : c ∉ (entryExponent true (!t) u v).support := by
      rw [entryExponent_support] at hc ⊢
      obtain ⟨z,_,rfl⟩ := mem_image.mp hc
      intro hx
      obtain ⟨w,_,h⟩ := mem_image.mp hx
      cases t <;> simp [lineEntry] at h
    rw [Finsupp.notMem_support_iff.mp hn, add_zero]
    exact h₁ c
  · rw [Finsupp.notMem_support_iff.mp hc, zero_add]
    exact h₂ c

end SymFun.HookRibbon.Circular
