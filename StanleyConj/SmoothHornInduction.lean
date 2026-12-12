import StanleyConj.SmoothHornDetection
import StanleyConj.SmoothHornSeparation
import StanleyConj.SmoothHornSwap
import StanleyConj.SmoothHornMove
import StanleyConj.SmoothHornEtale
import StanleyConj.SmoothHornFixedDecomposition

/-!
# Induction on the number of output boxes

This implements the binary splitting argument of §§3–4 in
`notes/smoothness_horn_resolvent.md` (11 December 2026). The induction treats
all abscissa-fixed points in a chart. It proves positivity of the chart
coefficient together with isotropy when the coefficient is one. At the
monomial point the Horn obstruction first gives a split in one of the
two coordinate orientations if isotropy fails.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn
open WGA MvPolynomial Flags YoungDiagram

variable {μ ν lam μ₁ ν₁ lam₁ μ₂ ν₂ lam₂ : YoungDiagram}

/-- **Cited theorem.** For two triples of nonzero Littlewood–Richardson
multiplicity, taking multiset unions of rows on the three sides gives a
multiplicity at least that of the first triple.

**Source.** Christian Gutschwager, *Generalised Stretched Littlewood-Richardson
Coefficients*, [arXiv:0904.4778v3](https://arxiv.org/pdf/0904.4778v3),
§3, Lemma 3.1, p. 4. Checked the two nonvanishing hypotheses, the
inequality for multiset union and its deduction by conjugation in the
versioned PDF on 11 December 2026. The source puts the output first in
`c(λ; μ, ν)`. We use the second inequality. A multiset union of rows
adds column lengths, since column `j` counts rows longer than `j`.
The integer coefficients are read in ℚ. -/
theorem gutschwager2011_lem_3_1_row_union
    (h₁ : lrCoeff μ₁ ν₁ lam₁ ≠ 0) (h₂ : lrCoeff μ₂ ν₂ lam₂ ≠ 0)
    (hm : ∀ j, μ.colLen j = μ₁.colLen j + μ₂.colLen j)
    (hn : ∀ j, ν.colLen j = ν₁.colLen j + ν₂.colLen j)
    (hl : ∀ j, lam.colLen j = lam₁.colLen j + lam₂.colLen j) :
    lrCoeff μ₁ ν₁ lam₁ ≤ lrCoeff μ ν lam := by
  sorry

/-- At matching sizes a positive coefficient bounded by one is one.
We use the integral dimension in Belkale's section construction because
the project's Schur coefficient is defined over ℚ. -/
theorem one_of_positive_le_one (hs : lam.size = μ.size + ν.size)
    (hp : 0 < lrCoeff μ ν lam) (hle : lrCoeff μ ν lam ≤ 1) : lrCoeff μ ν lam = 1 := by
  let r := lam.length + 1
  let w := lam.rowLen 0 + 1
  have hl : Fits r w lam := ⟨Nat.le_succ _,Nat.le_succ _⟩
  obtain ⟨hm,hn⟩ := fits_of_positive hs hp hl
  obtain ⟨d,hd,-⟩ := belkale_0511664v1_sec_3_5_sections (Equiv.refl (Fin r))
    (Equiv.refl (Fin w)) (Nat.succ_pos _) (Nat.succ_pos _) hm hn hl hs hp
  rw [← hd] at hp hle ⊢
  have h : 0 < d := by exact_mod_cast hp
  have h' : d ≤ 1 := by exact_mod_cast hle
  rw [show d = 1 by omega, Nat.cast_one]

/-- The product trace form vanishes on every pair of tangent vectors to
the reduced correspondence at this chart point. -/
def IsotropicAt (μ ν lam : YoungDiagram) (z : TVar μ ν lam → ℂ) : Prop :=
  ∀ v ∈ tanAt (unionIdeal μ ν lam) z, ∀ w ∈ tanAt (unionIdeal μ ν lam) z,
    sympT μ ν lam v w = 0

/-- The induction conclusion for all abscissa-fixed points of output
size `n`. Each such chart has a positive coefficient. At coefficient
one all its fixed points have isotropic tangent spaces. -/
def FixedConclusion (n : ℕ) : Prop :=
  ∀ {μ ν lam : YoungDiagram}, lam.size = n → 0 < lam.size →
    lam.size = μ.size + ν.size → ∀ z ∈ zeroLocus ℂ (unionIdeal μ ν lam),
    (∀ i, wT μ ν lam i .e1 ≠ 0 → z i = 0) →
    0 < lrCoeff μ ν lam ∧ (lrCoeff μ ν lam = 1 → IsotropicAt μ ν lam z)

/-- A split fixed point satisfies both conclusions by the induction
hypothesis on each smaller output. Additivity of column lengths bounds
both local coefficients, and étale lifting adds the two isotropy identities. -/
theorem of_split (ih : ∀ n < lam.size, FixedConclusion n)
    (hs : lam.size = μ.size + ν.size)
    {z : TVar μ ν lam → ℂ} {x : TVar μ₁ ν₁ lam₁ → ℂ} {y : TVar μ₂ ν₂ lam₂ → ℂ}
    (hz : z ∈ zeroLocus ℂ (unionIdeal μ ν lam)) (s : FixedSplit z x y) :
    0 < lrCoeff μ ν lam ∧ (lrCoeff μ ν lam = 1 → IsotropicAt μ ν lam z) := by
  obtain ⟨hx,hy,hiso⟩ := etale_split hs s.hm s.hn s.hl hz s.h₁ s.h₂ s.h₃ s.h₄ s.h₅ s.h₆ s.h₇
  have hsmall : lam₁.size < lam.size ∧ lam₂.size < lam.size := by
    rw [s.hl]
    exact ⟨Nat.lt_add_of_pos_right s.hp₂, Nat.lt_add_of_pos_left s.hp₁⟩
  obtain ⟨ha,hax⟩ := ih _ hsmall.1 rfl s.hp₁ s.hs₁ x hx s.hf₁
  obtain ⟨hb,hby⟩ := ih _ hsmall.2 rfl s.hp₂ s.hs₂ y hy s.hf₂
  have h₁ := gutschwager2011_lem_3_1_row_union ha.ne' hb.ne' s.cm s.cn s.cl
  have h₂ : lrCoeff μ₂ ν₂ lam₂ ≤ lrCoeff μ ν lam :=
    gutschwager2011_lem_3_1_row_union hb.ne' ha.ne'
      (fun j => (s.cm j).trans (Nat.add_comm _ _))
      (fun j => (s.cn j).trans (Nat.add_comm _ _))
      (fun j => (s.cl j).trans (Nat.add_comm _ _))
  refine ⟨ha.trans_le h₁, fun hc => ?_⟩
  rw [hc] at h₁ h₂
  exact hiso (hax (one_of_positive_le_one s.hs₁ ha h₁))
    (hby (one_of_positive_le_one s.hs₂ hb h₂))

/-- A Horn obstruction forces isotropy at the monomial point when the
smaller fixed loci satisfy the induction conclusion. The nonzero trace
rules out the single-support alternative of the decomposition. -/
theorem isotropic_of_obstruction (ih : ∀ n < lam.size, FixedConclusion n)
    (hp : 0 < lam.size) (hs : lam.size = μ.size + ν.size) (hc : lrCoeff μ ν lam = 1)
    (hne : relativeX μ ν lam μ.size ν.size ∉ tanAt (unionIdeal μ ν lam) 0) :
    IsotropicAt μ ν lam 0 := by
  intro v hv w hw
  by_contra hb
  have hon := onUnion_of_lrCoeff hs (by rw [hc]; exact one_ne_zero)
  obtain ⟨z,hz,hf,ht,x,hx,y,hy,hn⟩ := separated_of_nonisotropic hs hon hne hv hw hb
  rcases fixed_decomposition hp hz hf with ⟨_,_,he,-⟩ | ⟨_,_,_,_,_,_,_,_,s⟩
  · exact ht he
  · exact hn ((of_split ih hs hz s).2 hc x hx y hy)

/-- A nonempty diagram contains at least one cell. -/
theorem size_pos_of_ne_bot (h : μ ≠ ⊥) : 0 < μ.size := by
  by_contra! he
  have h' : μ.cells = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
  exact h (YoungDiagram.ext h')

/-- Under the induction hypothesis, every monomial point of multiplicity
one is isotropic. Deal with empty inputs by the diagonal graph. Otherwise
choose the orientation of the Horn obstruction, transposing back if needed. -/
theorem isotropic_origin (ih : ∀ n < lam.size, FixedConclusion n)
    (hc : lrCoeff μ ν lam = 1) : IsotropicAt μ ν lam 0 := by
  have hs : lam.size = μ.size + ν.size := (lrCoeff_eq_one_size hc).symm
  by_cases he : μ = ⊥ ∨ ν = ⊥
  · have hon := onUnion_of_lrCoeff hs (by rw [hc]; exact one_ne_zero)
    exact (smoothAtDim_iff_tanAt_isotropic hs hon).mp
      (smoothAtDim_of_lrCoeff_eq_one_of_bot hc he)
  obtain ⟨hm,hn⟩ := not_or.mp he
  have ha := size_pos_of_ne_bot hm
  have hb := size_pos_of_ne_bot hn
  rcases obstruction_or_transpose ha hb hc with h | h
  · exact isotropic_of_obstruction ih (by omega) hs hc h
  · apply isotropic_of_transpose
    exact isotropic_of_obstruction (by rw [size_transpose]; exact ih)
      (by rw [size_transpose]; omega) (by simp only [size_transpose, hs])
      (by rw [gutschwager2011_sec_2_conjugation, hc]) h

/-- Strong induction on the number of output boxes proves the fixed
point conclusion. A point supported at one ordinate is a translate of
the monomial point. A split point uses only smaller output sizes. -/
theorem fixed_conclusion (n : ℕ) : FixedConclusion n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro μ ν lam he hp hs z hz hf
    subst n
    rcases fixed_decomposition hp hz hf with
      ⟨P,hP,_,hμ,hν,hl⟩ | ⟨_,_,_,_,_,_,_,_,s⟩
    · obtain ⟨hon,ht⟩ := move_to_origin hz hP hμ hν hl
      exact ⟨positive_of_onUnion hs hon, fun hc => ht (isotropic_origin ih hc)⟩
    · exact of_split ih hs hz s

/-- For any Littlewood–Richardson coefficient equal to one the reduced
union correspondence has a linear tangent cone of dimension twice the
number of output boxes. Membership uses the project's proof of `F_K`.
The tangent criterion turns the isotropy conclusion into smoothness. -/
theorem smoothAtDim_of_one (hc : lrCoeff μ ν lam = 1) :
    KTT.SmoothAtDim (μ, ν, lam) (2 * lam.size) := by
  have hs : lam.size = μ.size + ν.size := (lrCoeff_eq_one_size hc).symm
  have hon := onUnion_of_lrCoeff hs (by rw [hc]; exact one_ne_zero)
  exact (smoothAtDim_iff_tanAt_isotropic hs hon).mpr
    (isotropic_origin (fun n _ => fixed_conclusion n) hc)

end UnionCorr.StanleySmooth.Horn
