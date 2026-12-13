import StanleyConj.MonomialBasis
import EnumerativeCombinatorics.SymmetricFunction.OmegaSchur
import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct
import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.BZPattern

/-!
# Littlewood–Richardson tableaux, conjugation and addition of rows

We use the classical coefficients of Axiom Math's
[EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics/tree/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics)
with the two inputs first. The tableau count gives integrality and interprets
multiplicity one. For two triples of nonzero multiplicity we add a fixed
Berenstein–Zelevinsky pattern for the second triple to each pattern for
the first. The line sums add and all partial sums stay nonnegative.
Cancellation gives the injection. Conjugation turns the resulting bound
for componentwise row sums into the bound for multiset unions of rows.

References are to R. P. Stanley, *Enumerative Combinatorics*, Vol. 2 (1999),
Chapter 7 and Appendix 1.
-/

noncomputable section

open EnumerativeCombinatorics hiding lrCoeff
namespace SchurFacts

/-- The partition of the diagram's size in the convention used for tableau content. -/
def contentPartition (ν : YoungDiagram) : ν.size.Partition :=
  (partitionEquivYoungDiagram ν.size).symm ⟨ν, rfl⟩

/-- Littlewood–Richardson tableaux of shape `λ/μ` and content `ν`.
The entry `i` (starting at zero) occurs as often as the length of row `i`
of `ν`. The reverse reading word is a lattice word. -/
abbrev LRTableaux (μ ν lam : YoungDiagram) :=
  {T : SkewSemistandardYoungTableau lam μ // IsLRTableau (contentPartition ν) T}

/-- Stanley, Theorem A1.3.3, p. 432, in the input order of `lrCoeff`.
The two diagrams defining the skew shape are arbitrary. -/
theorem lrCoeff_eq_card_tableaux (μ ν lam : YoungDiagram) :
    lrCoeff μ ν lam = (Nat.card (LRTableaux μ ν lam) : ℚ) := by
  have h := lrCoeff_eq_card_isLRTableau (lam := lam) (mu := μ) (contentPartition ν)
  rw [contentPartition, youngDiagramOf_partitionEquivYoungDiagram_symm] at h
  exact h

/-- Multiplicity one means that exactly one LR tableau has the prescribed
shape and content. This includes the empty skew shape. -/
theorem lrCoeff_eq_one_iff_unique_tableau (μ ν lam : YoungDiagram) :
    lrCoeff μ ν lam = 1 ↔ ∃ T : LRTableaux μ ν lam, ∀ U, U = T := by
  rw [lrCoeff_eq_card_tableaux, ← Nat.card_eq_one_iff_exists]
  norm_cast

/-- Conjugating all three diagrams preserves the coefficient.
Stanley, Proposition 7.9.5 and Theorem 7.14.5, p. 333, give the Hall
isometry and its action on Schur functions. -/
theorem lrCoeff_transpose (μ ν lam : YoungDiagram) :
    lrCoeff μ.transpose ν.transpose lam.transpose = lrCoeff μ ν lam := by
  have mem (ρ : YoungDiagram) : schurFun ℚ ρ ∈ symmetricFunctions ℚ := schurFun_mem _
  have h := hallInner_omegaInvolution (mem lam) ((symmetricFunctions ℚ).mul_mem (mem μ) (mem ν))
  rw [(omega_spec ℚ).2.1 _ (mem μ) _ (mem ν), omegaInvolution_schurFun,
    omegaInvolution_schurFun, omegaInvolution_schurFun] at h
  exact h

namespace BZ

/-- Successive row differences in the order used for the two inputs of A1.3.11. -/
def gap (ρ : YoungDiagram) (i : ℕ) : ℕ := ρ.rowLen (i - 1) - ρ.rowLen i

/-- EC reverses the order of the output row differences. -/
abbrev Patterns (r : ℕ) (μ ν lam : YoungDiagram) :=
  {y // IsBZPattern r (fun i => gap lam (r - i)) (gap μ) (gap ν) y}

/-- Gaps add under componentwise addition of row lengths. -/
theorem gap_add {ρ ρ₁ ρ₂ : YoungDiagram} (h : ∀ j, ρ.rowLen j = ρ₁.rowLen j + ρ₂.rowLen j)
    (i : ℕ) : gap ρ i = gap ρ₁ i + gap ρ₂ i := by
  have := ρ₁.rowLen_anti (i - 1) i (Nat.sub_le _ _)
  have := ρ₂.rowLen_anti (i - 1) i (Nat.sub_le _ _)
  simp only [gap, h]
  omega

/-- Size is additive under componentwise addition of rows. -/
theorem size_add {ρ ρ₁ ρ₂ : YoungDiagram} (h : ∀ j, ρ.rowLen j = ρ₁.rowLen j + ρ₂.rowLen j) :
    ρ.size = ρ₁.size + ρ₂.size := by
  let r := ρ.length + ρ₁.length + ρ₂.length
  simp only [← YoungDiagram.sum_range_rowLen_of_length_le (show ρ.length ≤ r by unfold r; omega),
    ← YoungDiagram.sum_range_rowLen_of_length_le (show ρ₁.length ≤ r by unfold r; omega),
    ← YoungDiagram.sum_range_rowLen_of_length_le (show ρ₂.length ≤ r by unfold r; omega), h,
    Finset.sum_add_distrib]

/-- Stanley, Theorem A1.3.11, p. 437, for a common rank at least the
size of the output. Size matching then bounds the number of rows of all
three diagrams by this rank. -/
theorem lrCoeff_eq_card_patterns {μ ν lam : YoungDiagram} {r : ℕ}
    (he : μ.size + ν.size = lam.size) (hr : lam.size ≤ r) :
    lrCoeff μ ν lam = (Nat.card (Patterns r μ ν lam) : ℚ) ∧
    Finite (Patterns r μ ν lam) := by
  obtain ⟨m, hm⟩ := exists_youngDiagramOf_eq (n := μ.size) μ rfl
  obtain ⟨n, hn⟩ := exists_youngDiagramOf_eq (n := ν.size) ν rfl
  obtain ⟨l, hl⟩ := exists_youngDiagramOf_eq (n := lam.size) lam rfl
  have hh := lrCoeff_eq_card_isBZPattern (r := r) l m n ((card_parts_le l).trans hr)
    ((card_parts_le m).trans (by omega)) ((card_parts_le n).trans (by omega)) he.symm
  have L : bzL r l = fun i => gap lam (r - i) := by
    funext i
    simp only [gap, bzL, ← rowLen_youngDiagramOf, hl]
  have M : bzM m = gap μ := by
    funext i
    simp only [gap, bzM, ← rowLen_youngDiagramOf, hm]
  have N : bzM n = gap ν := by
    funext i
    simp only [gap, bzM, ← rowLen_youngDiagramOf, hn]
  rw [L, M, N, hm, hn, hl] at hh
  exact hh

/-- Pointwise addition adds the three line sums and all the partial sums. -/
theorem add_pattern {r : ℕ} {μ ν lam μ₁ ν₁ lam₁ μ₂ ν₂ lam₂ : YoungDiagram}
    (hm : ∀ j, μ.rowLen j = μ₁.rowLen j + μ₂.rowLen j)
    (hn : ∀ j, ν.rowLen j = ν₁.rowLen j + ν₂.rowLen j)
    (hl : ∀ j, lam.rowLen j = lam₁.rowLen j + lam₂.rowLen j)
    (a : Patterns r μ₁ ν₁ lam₁) (b : Patterns r μ₂ ν₂ lam₂) :
    IsBZPattern r (fun i => gap lam (r - i)) (gap μ) (gap ν) (a.val + b.val) := by
  have hadd (i j k : ℕ) : bzAt (a.val + b.val) i j k = bzAt a.val i j k + bzAt b.val i j k := by
    unfold bzAt
    split <;> simp
  intro c hc hcr
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := a.property c hc hcr
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ := b.property c hc hcr
  simp only [hadd, Finset.sum_add_distrib, gap_add hm, gap_add hn, gap_add hl, Nat.cast_add]
  exact ⟨⟨congrArg₂ (· + ·) x u, fun s hs => add_nonneg (hx s hs) (hu s hs)⟩,
         ⟨congrArg₂ (· + ·) y v, fun s hs => add_nonneg (hy s hs) (hv s hs)⟩,
         ⟨congrArg₂ (· + ·) z w, fun s hs => add_nonneg (hz s hs) (hw s hs)⟩⟩

end BZ

open BZ in
/-- For two triples of nonzero multiplicity, componentwise addition of
rows gives a multiplicity at least that of the first triple. This proves
the first inequality of C. Gutschwager, *Generalised Stretched
Littlewood-Richardson Coefficients*, [arXiv:0904.4778v3](https://arxiv.org/pdf/0904.4778v3),
Lemma 3.1, p. 4, by an injection of patterns. -/
theorem lrCoeff_le_of_rowLen_add {μ ν lam μ₁ ν₁ lam₁ μ₂ ν₂ lam₂ : YoungDiagram}
    (h₁ : lrCoeff μ₁ ν₁ lam₁ ≠ 0) (h₂ : lrCoeff μ₂ ν₂ lam₂ ≠ 0)
    (hm : ∀ j, μ.rowLen j = μ₁.rowLen j + μ₂.rowLen j)
    (hn : ∀ j, ν.rowLen j = ν₁.rowLen j + ν₂.rowLen j)
    (hl : ∀ j, lam.rowLen j = lam₁.rowLen j + lam₂.rowLen j) :
    lrCoeff μ₁ ν₁ lam₁ ≤ lrCoeff μ ν lam := by
  have hs := lrCoeff_ne_zero_size h₁
  have ht := lrCoeff_ne_zero_size h₂
  have hsize := size_add hl
  obtain ⟨hA, _⟩ := lrCoeff_eq_card_patterns hs (show lam₁.size ≤ lam.size by omega)
  obtain ⟨hB, _⟩ := lrCoeff_eq_card_patterns ht (show lam₂.size ≤ lam.size by omega)
  obtain ⟨hC, hfin⟩ := lrCoeff_eq_card_patterns
    (show μ.size + ν.size = lam.size by rw [size_add hm, size_add hn]; omega) le_rfl
  have hb : Nonempty (Patterns lam.size μ₂ ν₂ lam₂) := by
    by_contra! he
    exact h₂ (by rw [hB, Nat.card_of_isEmpty, Nat.cast_zero])
  obtain ⟨b⟩ := hb
  let f : Patterns lam.size μ₁ ν₁ lam₁ → Patterns lam.size μ ν lam :=
    fun a => ⟨a.val + b.val, add_pattern hm hn hl a b⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (add_right_cancel (congrArg Subtype.val h))
  rw [hA, hC]
  exact_mod_cast Nat.card_le_card_of_injective f hf

end SchurFacts
