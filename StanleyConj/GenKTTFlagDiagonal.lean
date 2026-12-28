import StanleyConj.GenKTTFlip
import StanleyConj.GenKTTRegrouping

/-!
# Diagonal evaluations after flag restriction

This module proves that the restriction map (8) of `notes/geometric_ktt/horn_separation.md`, §4,
is injective under two hypotheses. One is the incidence property `FlagSplit.preservesTests`. The
other is an upper bound for the dimension of the space of determinant sections.

P. Belkale, *Geometric proof of a conjecture of Fulton*,
[arXiv:math/0511664v1](https://arxiv.org/pdf/math/0511664), Section 3.5, p. 6, gives as many pairs
of flags as the Schur coefficient, such that the section of the j-th pair is nonzero at the row
flag of the i-th pair exactly when `i = j`. The corresponding determinant sections are linearly
independent. If each of these row flags can be replaced by an interleaved flag with the same
nonvanishing tests, the restricted sections are linearly independent too. When the dimension of
the section space is at most the number of pairs, the restriction is therefore injective.

The pairs come from the cited theorem `belkale_0511664v1_sec_3_5_sections` of
`SmoothHornSections`. The linear independence of the explicit determinants is proved here.
-/

noncomputable section

namespace UnionCorr.KTT
open StanleySmooth.Horn.Flags Module
open scoped TensorProduct

variable {ι κ α β : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {T : Pattern ι κ} {U : Pattern α κ} {V : Pattern β κ}

/-- There are `d` pairs `(F i, G i)` of row bases and column bases such that `F i` is transverse
to `G j` exactly when `i = j`. The values of the determinants are not normalized. -/
def FlagDiagonal (T : Pattern ι κ) (d : ℕ) : Prop :=
  ∃ (F : Fin d → FlagBases ι) (G : Fin d → FlagBases κ),
    ∀ i j, Transverse T (F i).val (G j).val ↔ i = j

/-- Let `c` be the Schur coefficient of a size-matched triple which fits in a rectangle with
positive sides. If `c` is positive, the box pattern has a diagonal family of `c` pairs. This
translates Belkale's diagonal evaluations, cited in `SmoothHornSections`, to the pattern
`Flags.boxes`. -/
theorem flagDiagonal_of_positive {r w : ℕ} {μ ν lam : YoungDiagram}
    (u : ι ≃ Fin r) (v : κ ≃ Fin w) (hr : 0 < r) (hw : 0 < w)
    (hm : Fits r w μ) (hn : Fits r w ν) (hl : Fits r w lam)
    (hs : lam.size = μ.size + ν.size) (hc : 0 < lrCoeff μ ν lam) :
    ∃ d : ℕ, (d : ℚ) = lrCoeff μ ν lam ∧ FlagDiagonal (boxes u v μ ν lam) d := by
  obtain ⟨d, hd, _, _, he, A, B, hb, h⟩ :=
    belkale_0511664v1_sec_3_5_sections u v hr hw hm hn hl hs hc
  refine ⟨d, hd, fun i => ⟨A i,(hb i).1⟩, fun j => ⟨B j,(hb j).2⟩, ?_⟩
  intro i j
  rw [← schubert_eq]
  exact (he _ _ (hb i).1 (hb j).2).symm.trans (h i j)

/-- Injectivity of the matrix of evaluations follows from the zero
pattern. It suffices to test one entry of a linear combination at a time. -/
private theorem independent_of_diagonal {M : Type} [AddCommGroup M] [Module ℂ M]
    {d : ℕ} (g : Fin d → M) (e : Fin d → M →ₗ[ℂ] ℂ)
    (he : ∀ i j, e i (g j) ≠ 0 ↔ i = j) : LinearIndependent ℂ g := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have hh := congrArg (e i) h
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hh
  · rw [map_smul, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right ((he i i).mpr rfl)
  intro j _ hj
  rw [map_smul, not_ne_iff.mp (mt (he i j).mp (Ne.symm hj)), smul_zero]

/-- The dimension of the determinant space is at least the number of pairs in a diagonal family.
The proof uses only which determinants vanish. -/
theorem FlagDiagonal.le_finrank {d : ℕ} (h : FlagDiagonal T d) (t : FlagOrder T) :
    d ≤ finrank ℂ (flagSpan t) := by
  obtain ⟨F,G,h⟩ := h
  have hi := independent_of_diagonal (fun i => flagSection t (G i))
    (fun i => (LinearMap.proj (F i)).comp (flagSpan t).subtype)
    (fun i j => (flagDet_ne_zero_iff t _ _).trans (h i j))
  simpa using hi.fintype_card_le_finrank

/-- The incidence property of a row splitting. Every triple `F` of row bases which is transverse
to some column bases can be replaced by a direct sum of bases `L` and `R` of the two summands
which is transverse to exactly the same column bases. -/
def FlagSplit.preservesTests (D : FlagSplit T U V) : Prop :=
  ∀ F : FlagBases ι, (∃ G : FlagBases κ, Transverse T F.val G.val) →
    ∃ L : FlagBases α, ∃ R : FlagBases β, ∀ G : FlagBases κ,
      Transverse T (D.join L.val R.val) G.val ↔ Transverse T F.val G.val

/-- If the splitting has the incidence property and `T` has a diagonal family of `d` pairs, then
restriction to interleaved bases has rank at least `d`. The determinants at the old and the new
row bases vanish for the same column bases. Their nonzero values need not be related. -/
theorem FlagSplit.restriction_rank (D : FlagSplit T U V)
    (t : FlagOrder T) (hD : D.preservesTests) {d : ℕ} (h : FlagDiagonal T d) :
    d ≤ finrank ℂ (LinearMap.range (D.onJoin t)) := by
  obtain ⟨F,G,h⟩ := h
  choose L R he using fun i => hD (F i) ⟨G i,(h i i).mpr rfl⟩
  let f : Fin d → LinearMap.range (D.onJoin t) :=
    fun i => (D.onJoin t).rangeRestrict (flagSection t (G i))
  have hi : LinearIndependent ℂ f := by
    apply independent_of_diagonal f
      (fun i => (LinearMap.proj (R i)).comp ((LinearMap.proj (L i)).comp
        (LinearMap.range (D.onJoin t)).subtype))
    intro i j
    change flagDet t (D.join (L i).val (R i).val) (G j).val ≠ 0 ↔ i = j
    exact (flagDet_ne_zero_iff t _ _).trans ((he i (G j)).trans (h i j))
  simpa using hi.fintype_card_le_finrank

/-- The restriction map (8) is injective if the splitting has the incidence property, `T` has a
diagonal family of `d` pairs, and the space of determinant sections has dimension at most `d`. -/
theorem FlagSplit.restrict_injective (D : FlagSplit T U V)
    (t : FlagOrder T) (u : FlagOrder U) (v : FlagOrder V)
    (hD : D.preservesTests) {d : ℕ} (h : FlagDiagonal T d)
    (hd : finrank ℂ (flagSpan t) ≤ d) : Function.Injective (D.restrict t u v) := by
  have hl := D.restriction_rank t hD h
  have hdim := (D.onJoin t).finrank_range_add_finrank_ker
  have hk : finrank ℂ (LinearMap.ker (D.onJoin t)) = 0 := by omega
  have hi := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)
  intro a b he
  apply hi
  funext F H
  exact (D.restrict_eval t u v a F H).symm.trans
    ((congrArg (fun p => tensorValues (flagSpan u) (flagSpan v) p F H) he).trans
      (D.restrict_eval t u v b F H))

end UnionCorr.KTT
