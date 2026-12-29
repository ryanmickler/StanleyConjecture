import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.BZPattern
import StanleyConj.UnionBallotCancel

/-!
# Ballot flags and triangular arrays

Translate the fixed points in §2 of `notes/skew_flag_lr/reflection.md`
(29 December 2026) to the row counts of EnumerativeCombinatorics, BZPattern.lean
at 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. Only the elementary array
conditions are used here.
-/

noncomputable section
namespace UnionCorr.Horizontal.Ballot
open Finset EnumerativeCombinatorics YoungDiagram

variable {A a : Grid} {μ ν lam : YoungDiagram} {n : ℕ}

/-- The row multiplicities of the successive strips. -/
def diff (A : Grid) : Grid := fun p j => A p (j+1) - A p j

/-- Reconstruct the diagram after the first j strips. -/
def build (μ : YoungDiagram) (a : Grid) : Grid :=
  fun p j => μ.rowLen p + ∑ i ∈ range j, a p i

/-- Differences recover the original row multiplicities. -/
theorem diff_build (μ : YoungDiagram) (a : Grid) : diff (build μ a) = a := by
  funext p j
  simp [diff,build,sum_range_succ]

/-- Summing the strip multiplicities recovers the flag. -/
theorem build_diff (h : Fits μ lam n A) : build μ (diff A) = A := by
  funext p j
  simp only [build,diff,sum_range_sub (A p), h.start]
  omega

/-- Before row p no letter of index at least p has occurred in a ballot flag. -/
theorem diagonal (h : Fits μ lam n A) (g : Good n A) (p j : ℕ)
    (hp : p ≤ j) (hj : j < n) : mass A j p = 0 := by
  induction p generalizing j with
  | zero => simp [mass]
  | succ p ih =>
    cases j with
    | zero => omega
    | succ j =>
      have ht := g p (by omega) j hj
      unfold excess at ht
      rw [ih j (by omega) (by omega)] at ht
      have hn : 0 ≤ mass A (j+1) (p+1) :=
        sum_nonneg fun t _ => sub_nonneg.mpr (h.step t _)
      omega

/-- Triangular support follows from the ballot inequalities. -/
theorem support (h : Fits μ lam n A) (g : Good n A) (p j : ℕ)
    (hp : n ≤ p ∨ p < j) : diff A p j = 0 := by
  unfold diff
  rcases hp with ht|ht
  · rw [h.zero _ _ ht,h.zero _ _ ht,sub_self]
  by_cases hj : j < n
  · have ha := diagonal h g (p+1) j ht hj
    rw [mass_succ,diagonal h g p j ht.le hj,zero_add] at ha
    exact ha
  · rw [h.finish _ _ (by omega),h.finish _ _ (by omega),sub_self]

/-- Partial sums are constant once past the diagonal. -/
theorem stable (μ : YoungDiagram) (a : Grid) (p : ℕ) (hz : ∀ j, p < j → a p j = 0)
    (j : ℕ) (hj : p < j) : build μ a p j = build μ a p (p+1) := by
  unfold build
  congr 1
  exact (sum_subset (range_mono (show p+1 ≤ j from hj))
    (fun t _ ht => hz t (by simp at ht; omega))).symm

/-- Row differences send ballot flags to LR arrays. -/
theorem toArray (x : Locus μ ν lam n) :
    IsLRArray n lam.rowLen ν.rowLen μ.rowLen (diff x.val) := by
  obtain ⟨A,h,g,hd⟩ := x
  change IsLRArray _ _ _ _ (diff A)
  refine ⟨fun p j => sub_nonneg.mpr (h.step p j), support h g, ?_, ?_, ?_, ?_⟩
  · intro p hp
    change build μ (diff A) p (p+1) = _
    rw [← stable μ _ p (fun j hj => support h g p j (.inr hj)) n hp, build_diff h,h.finish _ _ le_rfl]
  · intro j hj
    exact hd ⟨j,hj⟩
  · intro p _ j _
    change build μ (diff A) (p+1) (j+1) ≤ build μ (diff A) p j
    rw [build_diff h]
    exact h.cross p j
  · intro p hp j hj
    exact sub_nonpos.mp (g p hp j (by omega))

/-- Every reconstructed row becomes the prescribed output beyond its diagonal. -/
theorem build_end (h : IsLRArray n lam.rowLen ν.rowLen μ.rowLen a)
    (hm : μ.length ≤ n) (hl : lam.length ≤ n) (p j : ℕ) (hx : p < j ∨ n ≤ p) :
    build μ a p j = lam.rowLen p := by
  by_cases hp : p < n
  · rw [stable μ _ p (fun t ht => h.support p t (.inr ht)) j (by omega)]
    exact h.row p hp
  · have hb := le_of_not_gt hp
    simp [build,rowLen_eq_zero_of_length_le (hm.trans hb),
      rowLen_eq_zero_of_length_le (hl.trans hb),h.support p _ (Or.inl hb)]

/-- The array inequalities give all the horizontal flag conditions. -/
theorem build_fits (h : IsLRArray n lam.rowLen ν.rowLen μ.rowLen a)
    (hm : μ.length ≤ n) (hl : lam.length ≤ n) : Fits μ lam n (build μ a) := by
  have he := build_end h hm hl
  constructor
  · constructor
    · intro p i
      have ht := h.nonneg p i
      simp only [build,sum_range_succ]
      omega
    · intro p i
      by_cases hi : i ≤ p
      · by_cases hp : p+1 < n
        · exact h.col p hp i hi
        · rw [he _ _ (by omega),rowLen_eq_zero_of_length_le (hl.trans (by omega : n ≤ p+1))]
          exact add_nonneg (by simp) (sum_nonneg fun t _ => h.nonneg p t)
      · rw [he _ _ (by omega),he _ _ (by omega)]
        exact_mod_cast lam.rowLen_anti p (p+1) (by omega)
  · intro p
    simp [build]
  · intro p j hj
    exact he p j (by omega)
  · intro p j hp
    rw [he _ _ (.inr hp),rowLen_eq_zero_of_length_le (hl.trans hp),Nat.cast_zero]

/-- The triangular part supplies the missing vacuous prefix inequalities. -/
theorem build_good (h : IsLRArray n lam.rowLen ν.rowLen μ.rowLen a) :
    Good n (build μ a) := by
  intro p hp j _
  change (∑ t ∈ range (p+1), diff (build μ a) t (j+1)) -
    (∑ t ∈ range p, diff (build μ a) t j) ≤ 0
  rw [diff_build,sub_nonpos]
  by_cases hj : j < p
  · exact h.lattice p hp j hj
  · rw [sum_eq_zero (fun t ht => h.support t (j+1) (.inr (by have := mem_range.mp ht; omega)))]
    exact sum_nonneg fun t _ => h.nonneg t j

/-- The ballot fixed flags of the skew module correspond to the LR arrays. -/
def arrayEquiv (ν : YoungDiagram) (hm : μ.length ≤ n) (hl : lam.length ≤ n) :
    Locus μ ν lam n ≃ {a // IsLRArray n lam.rowLen ν.rowLen μ.rowLen a} where
  toFun x := ⟨diff x.val,toArray x⟩
  invFun x := ⟨build μ x.val,build_fits x.prop hm hl,build_good x.prop,fun j => by
    change (∑ t ∈ range n, diff (build μ x.val) t j) = _
    rw [diff_build]
    exact x.prop.content j j.isLt⟩
  left_inv x := Subtype.ext (build_diff x.prop.1)
  right_inv x := Subtype.ext (diff_build μ x.val)

end UnionCorr.Horizontal.Ballot
