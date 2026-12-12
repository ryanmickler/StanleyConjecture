import StanleyConj.SmoothHornDetection
import StanleyConj.SmoothHornSeparation
import StanleyConj.SmoothHornSwap
import StanleyConj.SmoothHornMove
import StanleyConj.SmoothHornEtale
import StanleyConj.SmoothHornFixedDecomposition

/-!
# Induction on the number of output boxes

The induction in §§3–4 of `notes/smoothness_horn_resolvent.md` (11 December 2026)
has two conclusions at each point fixed by scaling the abscissa. Its chart
has positive Schur coefficient, and if this coefficient is one then its
full tangent space is isotropic.

* `of_split` uses the induction hypothesis twice. Positivity lets us apply
  the row-union inequality before asking for isotropy of either factor.
* `isotropic_origin` proves isotropy at the monomial point. A failure would
  produce a split point of the same size, already covered by `of_split`.
* `fixed_conclusion` treats the remaining single-support points by translation
  to the origin. Only the two smaller outputs require recursive calls.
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
  obtain ⟨hm, hn⟩ := fits_of_positive hs hp hl
  obtain ⟨d, hd,-⟩ := belkale_0511664v1_sec_3_5_sections (Equiv.refl (Fin r))
    (Equiv.refl (Fin w)) (Nat.succ_pos _) (Nat.succ_pos _) hm hn hl hs hp
  rw [← hd] at hp hle ⊢
  have h : 0 < d := by exact_mod_cast hp
  have h' : d ≤ 1 := by exact_mod_cast hle
  rw [show d = 1 by omega, Nat.cast_one]

/-- The induction conclusion for all abscissa-fixed points of output
size `n`. Each such chart has a positive coefficient. At coefficient
one all its fixed points have isotropic tangent spaces. -/
def FixedConclusion (n : ℕ) : Prop :=
  ∀ {μ ν lam : YoungDiagram}, lam.size = n → 0 < lam.size →
    lam.size = μ.size + ν.size → ∀ z ∈ zeroLocus ℂ (unionIdeal μ ν lam),
    XFixedTriple z →
    0 < lrCoeff μ ν lam ∧ (lrCoeff μ ν lam = 1 → IsotropicAt μ ν lam z)

/-- In a split with positive coefficients on both blocks, each coefficient
is at most the coefficient of the original triple. Apply Gutschwager's
row-union inequality once in each order, using additivity of column lengths. -/
theorem FixedSplit.coeff_bounds
    {z : TVar μ ν lam → ℂ} {x : TVar μ₁ ν₁ lam₁ → ℂ} {y : TVar μ₂ ν₂ lam₂ → ℂ}
    (s : FixedSplit z x y) (ha : 0 < lrCoeff μ₁ ν₁ lam₁) (hb : 0 < lrCoeff μ₂ ν₂ lam₂) :
    lrCoeff μ₁ ν₁ lam₁ ≤ lrCoeff μ ν lam ∧ lrCoeff μ₂ ν₂ lam₂ ≤ lrCoeff μ ν lam := by
  refine ⟨gutschwager2011_lem_3_1_row_union ha.ne' hb.ne' s.cm s.cn s.cl, ?_⟩
  exact gutschwager2011_lem_3_1_row_union hb.ne' ha.ne'
    (fun j => (s.cm j).trans (Nat.add_comm _ _))
    (fun j => (s.cn j).trans (Nat.add_comm _ _))
    (fun j => (s.cl j).trans (Nat.add_comm _ _))

/-- A split fixed point has positive coefficient. If the coefficient is
one, both smaller coefficients are one by integrality. The étale comparison
then adds the two isotropy identities. -/
theorem of_split (ih : ∀ n < lam.size, FixedConclusion n)
    (hs : lam.size = μ.size + ν.size)
    {z : TVar μ ν lam → ℂ} {x : TVar μ₁ ν₁ lam₁ → ℂ} {y : TVar μ₂ ν₂ lam₂ → ℂ}
    (hz : z ∈ zeroLocus ℂ (unionIdeal μ ν lam)) (s : FixedSplit z x y) :
    0 < lrCoeff μ ν lam ∧ (lrCoeff μ ν lam = 1 → IsotropicAt μ ν lam z) := by
  obtain ⟨hx, hy, combine⟩ := etale_split hs s.hm s.hn s.hl hz s.h₁ s.h₂ s.h₃ s.h₄ s.h₅ s.h₆ s.h₇
  have hleft : lam₁.size < lam.size := s.hl.symm ▸ Nat.lt_add_of_pos_right s.hp₂
  have hright : lam₂.size < lam.size := s.hl.symm ▸ Nat.lt_add_of_pos_left s.hp₁
  obtain ⟨ha, isoLeft⟩ := ih _ hleft rfl s.hp₁ s.hs₁ x hx s.hf₁
  obtain ⟨hb, isoRight⟩ := ih _ hright rfl s.hp₂ s.hs₂ y hy s.hf₂
  obtain ⟨hle, hre⟩ := s.coeff_bounds ha hb
  refine ⟨ha.trans_le hle, fun hc => ?_⟩
  rw [hc] at hle hre
  exact combine (isoLeft (one_of_positive_le_one s.hs₁ ha hle))
    (isoRight (one_of_positive_le_one s.hs₂ hb hre))

/-- A Horn obstruction forces isotropy at the monomial point when the
smaller fixed loci satisfy the induction conclusion. The nonzero trace
rules out the single-support alternative of the decomposition. -/
theorem isotropic_of_obstruction (ih : ∀ n < lam.size, FixedConclusion n)
    (hp : 0 < lam.size) (hs : lam.size = μ.size + ν.size) (hc : lrCoeff μ ν lam = 1)
    (hne : relativeX μ ν lam μ.size ν.size ∉ tanAt (unionIdeal μ ν lam) 0) :
    IsotropicAt μ ν lam 0 := by
  intro v hv w hw
  by_contra hb
  obtain ⟨z, hz, hf, htrace, x, hx, y, hy, hpair⟩ :=
    separated_of_nonisotropic hs (onUnion_of_one hc) hne hv hw hb
  rcases fixed_decomposition hp hz hf with ⟨_, _, hzero, -⟩ | ⟨_, _, _, _, _, _, _, _, s⟩
  · exact htrace hzero
  · have hiso := (of_split ih hs hz s).2 hc
    exact hpair (hiso x hx y hy)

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
  · exact (smoothAtDim_iff_tanAt_isotropic hs (onUnion_of_one hc)).mp
      (smoothAtDim_of_lrCoeff_eq_one_of_bot hc he)
  obtain ⟨hm, hn⟩ := not_or.mp he
  have ha := size_pos_of_ne_bot hm
  have hb := size_pos_of_ne_bot hn
  rcases obstruction_or_transpose ha hb hc with h | h
  · exact isotropic_of_obstruction ih (by omega) hs hc h
  · have hc' := (gutschwager2011_sec_2_conjugation μ ν lam).trans hc
    apply isotropic_of_transpose
    exact isotropic_of_obstruction (by simpa only [size_transpose] using ih)
      (by rw [size_transpose]; omega) (lrCoeff_eq_one_size hc').symm hc' h

/-- Strong induction on the number of output boxes proves the fixed
point conclusion. A point supported at one ordinate is a translate of
the monomial point. A split point uses only smaller output sizes. -/
theorem fixed_conclusion (n : ℕ) : FixedConclusion n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro μ ν lam he hp hs z hz hf
    subst n
    rcases fixed_decomposition hp hz hf with
      ⟨P, hP, _, hμ, hν, hl⟩ | ⟨_, _, _, _, _, _, _, _, s⟩
    · obtain ⟨hon, ht⟩ := move_to_origin hz hP hμ hν hl
      exact ⟨positive_of_onUnion hs hon, fun hc => ht (isotropic_origin ih hc)⟩
    · exact of_split ih hs hz s

/-- For any Littlewood–Richardson coefficient equal to one the reduced
union correspondence has a linear tangent cone of dimension twice the
number of output boxes. Membership uses the project's proof of `F_K`.
The tangent criterion turns the isotropy conclusion into smoothness. -/
theorem smoothAtDim_of_one (hc : lrCoeff μ ν lam = 1) :
    KTT.SmoothAtDim (μ, ν, lam) (2 * lam.size) := by
  have hs : lam.size = μ.size + ν.size := (lrCoeff_eq_one_size hc).symm
  exact (smoothAtDim_iff_tanAt_isotropic hs (onUnion_of_one hc)).mpr
    (isotropic_origin (fun n _ => fixed_conclusion n) hc)

end UnionCorr.StanleySmooth.Horn
