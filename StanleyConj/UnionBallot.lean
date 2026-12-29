import StanleyConj.SchurLittlewoodRichardson
import StanleyConj.UnionBallotArrays
import StanleyConj.Homogeneity

/-!
# Classical Littlewood–Richardson by reflection of coordinate flags

A fixed-point proof of the numerical rule, following
`notes/skew_flag_lr/reflection.md` (29 December 2026), §§2–4.
The cancellation by a sign-reversing involution is known. See Stembridge,
A concise proof of the Littlewood–Richardson rule, Electron. J. Combin. 9
(2002), N5, and the earlier proofs cited in the note. The note describes
the involution by orthogonal complements of invariant subspaces.
The coordinate flags in the skew module give the horizontal-strip
determinant. At the first ballot violation, orthogonal complementation
on the unread single columns reverses the sign. The remaining row
multiplicities give the tableaux, using the array bijection
`EnumerativeCombinatorics.lrTableauEquiv` in BZPattern.lean (21382f1a).
This proof uses neither the library LR count nor a union specialization.
It works on fixed flags and makes no assertion in a Grothendieck ring.
-/

noncomputable section
namespace UnionCorr.Horizontal.Ballot
open EnumerativeCombinatorics hiding lrCoeff
open Finset YoungDiagram SchurFacts SymFun
open scoped Classical

/-- The content convention in the repository is the row-length sequence. -/
theorem content_rows (ν : YoungDiagram) : partitionPart (contentPartition ν) = ν.rowLen := by
  funext j
  rw [← rowLen_youngDiagramOf,contentPartition,youngDiagramOf_partitionEquivYoungDiagram_symm]

/-- A tableau of the specified type has the required skew size,
whether or not its word is ballot. -/
theorem tableau_size {μ ν lam : YoungDiagram} (T : SkewSemistandardYoungTableau lam μ)
    (h : ∀ j, T.content j = partitionPart (contentPartition ν) j) :
    μ.size + ν.size = lam.size := by
  rw [content_rows] at h
  have ht : (lam.cells \ μ.cells).card = ν.size := by
    rw [card_eq_sum_card_fiberwise (f := fun c => T c.1 c.2) (t := range ν.length)]
    · exact (sum_congr rfl (fun j _ => h j)).trans (sum_range_rowLen_of_length_le le_rfl)
    · intro c hc
      apply mem_range.mpr
      by_contra! he
      have hz := h (T c.1 c.2)
      rw [rowLen_eq_zero_of_length_le he] at hz
      have hp : 0 < T.content (T c.1 c.2) := card_pos.mpr ⟨c,mem_filter.mpr ⟨hc,rfl⟩⟩
      exact hp.ne' hz
  rw [add_comm,← ht]
  exact card_sdiff_add_card_eq_card (cells_subset_iff.mpr T.inner_le)

/-- Fixed flags in the ballot locus correspond to the LR tableaux.
The external input here converts arrays to fillings and checks the reading
word. It does not compute any Schur coefficient. -/
def tableauEquiv {μ ν lam : YoungDiagram} {n : ℕ}
    (hm : μ.length ≤ n) (hv : ν.length ≤ n) (hl : lam.length ≤ n)
    (hs : μ.size + ν.size = lam.size) :
    Locus μ ν lam n ≃ LRTableaux μ ν lam := by
  have hz (ρ : YoungDiagram) (h : ρ.length ≤ n) :
      ∀ p, n ≤ p → partitionPart (contentPartition ρ) p = 0 := by
    rw [content_rows]
    exact fun _ hp => rowLen_eq_zero_of_length_le (h.trans hp)
  have he := lrTableauEquiv (hz lam hl) (hz ν hv) (hz μ hm) ((Nat.add_comm _ _).trans hs).symm
  have he' : {a // IsLRArray n lam.rowLen ν.rowLen μ.rowLen a} ≃ LRTableaux μ ν lam := by
    rw [content_rows,content_rows,content_rows] at he
    have hy (ρ : YoungDiagram) : youngDiagramOf (contentPartition ρ) = ρ := by
      rw [contentPartition,youngDiagramOf_partitionEquivYoungDiagram_symm]
    rw [hy,hy] at he
    exact he.symm
  exact (arrayEquiv ν hm hl).trans he'

/-- Classical Littlewood–Richardson rule for arbitrary diagrams, including
empty shapes, noncontainment and mismatched sizes. This proof of Stanley,
Enumerative Combinatorics II (1999), Theorem A1.3.3, p. 432, uses the
coordinate-flag reflection in §§2–4 of the skew flag note, by a known cancellation. -/
theorem lrCoeff_eq_card_tableaux (μ ν lam : YoungDiagram) :
    lrCoeff μ ν lam = (Nat.card (LRTableaux μ ν lam) : ℚ) := by
  by_cases hs : μ.size + ν.size = lam.size
  · let n := μ.length + ν.length + lam.length
    have hm : μ.length ≤ n := by unfold n; omega
    have hv : ν.length ≤ n := by unfold n; omega
    have hl : lam.length ≤ n := by unfold n; omega
    rw [lrCoeff_eq_locus μ ν lam hl hv, Nat.card_congr (tableauEquiv hm hv hl hs)]
  · have : IsEmpty (LRTableaux μ ν lam) := ⟨fun T => hs (tableau_size T.val T.prop.1)⟩
    have hz : lrCoeff μ ν lam = 0 := by
      by_contra hn
      exact hs (lrCoeff_ne_zero_size hn)
    simp [hz]

end UnionCorr.Horizontal.Ballot
