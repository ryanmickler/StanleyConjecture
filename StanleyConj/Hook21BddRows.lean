import StanleyConj.Hook21BddPieri

/-!
# The row factors remaining after the full-strip Pieri coefficient cancels

This is the first step of equation (5) of our `notes/hook_family/double_pieri.md` (version of 12 December 2026), §4. We compute the same ratios by row pairs directly from
I. G. Macdonald, [*Symmetric Functions and Hall Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=347),
2nd ed. (1995), VI (6.13), p. 336. Only pairs involving the last row and
another growing row contribute to the quotient.
-/

open YoungDiagram SymFun

noncomputable section

namespace UnionCorr.Hook21Mac

open Classical BoxAux Zeta

variable {μ ρ lam : YoungDiagram} {r n : ℕ}

/-- Macdonald's row-pair product may be padded to a common square of
side `N` for all three strips. Beyond the last row the factors are one. -/
private theorem pieri_grid (μ lam : YoungDiagram) {N : ℕ} (hN : lam.length ≤ N) :
    vPieriCoeff μ lam = ∏ j ∈ Finset.range N, ∏ i ∈ Finset.range N, pg μ lam i j := by
  rw [vPieriCoeff]
  trans ∏ j ∈ Finset.range lam.length, ∏ i ∈ Finset.range N, pg μ lam i j
  · refine Finset.prod_congr rfl ?_
    intro j hj
    unfold pg
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨fun ⟨h, h'⟩ => ⟨by omega, h, h'⟩, fun ⟨_, h, h'⟩ => ⟨h, h'⟩⟩
  · apply Finset.prod_subset (Finset.range_mono hN)
    intro j _ hj
    have h := YoungDiagram.rowLen_eq_zero_of_length_le (not_lt.mp (Finset.mem_range.not.mp hj))
    apply Finset.prod_eq_one
    intro i _
    simp [pg, h]

/-- Contribution of a growing row strictly below the last box.
The row of the last box is still unchanged during the first step. -/
def below (μ lam : YoungDiagram) (r j : ℕ) : QQt :=
  if r < j ∧ stripRow μ lam j then tf (μ.rowLen r - μ.rowLen j - 1) (j - r - 1) else 1

/-- Contribution of a growing row strictly above the last box.
It has already grown by one at the second step. -/
def above (μ lam : YoungDiagram) (r i : ℕ) : QQt :=
  if i < r ∧ stripRow μ lam i then tf (μ.rowLen i - μ.rowLen r) (r - i - 1) else 1

/-- The correction at a row pair is trivial unless one of the indices is
the last row and the other row grows in the first step. -/
private theorem pg_chain (hs : KTT.IsVerticalStrip μ lam)
    (hr : lam.rowLen r = μ.rowLen r + 1)
    (hρ : ∀ i, ρ.rowLen i = if i = r then μ.rowLen r else lam.rowLen i) (i j : ℕ) :
    pg μ ρ i j * pg ρ lam i j = pg μ lam i j *
      ((if r = i then below μ lam r j else 1) * (if r = j then above μ lam r i else 1)) := by
  have hrr : ρ.rowLen r = μ.rowLen r := by simp [hρ]
  have hi := hs.2 i
  have hj := hs.2 j
  have hmi := Link.rowLen_le hs.1 i
  have hmj := Link.rowLen_le hs.1 j
  by_cases hir : i = r
  · subst i
    by_cases hlt : r < j
    · have hj' : ρ.rowLen j = lam.rowLen j := by rw [hρ, if_neg hlt.ne']
      by_cases hg : stripRow μ lam j
      · have he : lam.rowLen j = μ.rowLen j + 1 := by unfold stripRow at hg; omega
        have hanti := ρ.rowLen_anti _ _ hlt.le
        have hh := fac_eq (μ := μ) (lam := ρ) (a := μ.rowLen r - μ.rowLen j - 1)
          hlt (by omega) hrr (c := μ.rowLen j) rfl (hj'.trans he)
        simp [pg, hlt, hlt.ne, hrr, hj', he, hr, below, hg, hh]
      · have he : lam.rowLen j = μ.rowLen j := by unfold stripRow at hg; omega
        simp [pg, hlt.ne, hrr, hj', he, hr, below, hg]
    · simp [pg, below, above, hlt]
  · have hi' : ρ.rowLen i = lam.rowLen i := by rw [hρ, if_neg hir]
    by_cases hjr : j = r
    · subst j
      by_cases hlt : i < r
      · by_cases hg : stripRow μ lam i
        · have he : lam.rowLen i = μ.rowLen i + 1 := by unfold stripRow at hg; omega
          have hanti := μ.rowLen_anti _ _ hlt.le
          have hh := fac_eq (μ := ρ) (lam := lam) (a := μ.rowLen i - μ.rowLen r)
            (c := μ.rowLen r) hlt (by omega) hi'.symm hrr (by omega)
          simp [pg, hlt, Ne.symm hir, hrr, hi', he, hr, above, hg, hh]
        · have he : lam.rowLen i = μ.rowLen i := by unfold stripRow at hg; omega
          simp [pg, fac, hlt, Ne.symm hir, hrr, hi', he, hr, above, hg]
      · simp [pg, hlt, Ne.symm hir, above]
    · have hj' : ρ.rowLen j = lam.rowLen j := by rw [hρ, if_neg hjr]
      simp [pg, fac, Ne.symm hir, Ne.symm hjr, hi', hj']

/-- The contribution from each active row other than `r` is one telescoping
factor. The row `r` itself has weight one. -/
def interaction (μ : YoungDiagram) (r i : ℕ) : QQt :=
  if i < r then tf (μ.rowLen i - μ.rowLen r) (r - i - 1)
  else if r < i then tf (μ.rowLen r - μ.rowLen i - 1) (i - r - 1) else 1

/-- The product of two Pieri coefficients factors into the full-strip
coefficient and the interactions with the last row. This identity holds
before any division. -/
theorem pieri_interactions (hs : KTT.IsVerticalStrip μ lam) (hρl : ρ ≤ lam)
    (hr : lam.rowLen r = μ.rowLen r + 1)
    (hρ : ∀ i, ρ.rowLen i = if i = r then μ.rowLen r else lam.rowLen i) :
    vPieriCoeff μ ρ * vPieriCoeff ρ lam =
      vPieriCoeff μ lam *
        ∏ i ∈ (Finset.range lam.length).filter (stripRow μ lam), interaction μ r i := by
  have hrm : r ∈ Finset.range lam.length := by
    rw [Finset.mem_range]
    exact mem_iff_lt_colLen.mp (show (r, 0) ∈ lam from mem_iff_lt_rowLen.mpr (by omega))
  have hlen : ρ.length ≤ lam.length := MacDual.colLen_le_of_le hρl 0
  rw [pieri_grid _ _ hlen, pieri_grid _ _ (le_refl lam.length),
    pieri_grid μ lam (le_refl lam.length), ← Finset.prod_mul_distrib]
  simp only [← Finset.prod_mul_distrib, pg_chain hs hr hρ]
  simp only [Finset.prod_mul_distrib]
  have hb : (∏ j ∈ Finset.range lam.length, ∏ i ∈ Finset.range lam.length,
      if r = i then below μ lam r j else 1) =
      ∏ j ∈ Finset.range lam.length, below μ lam r j := by
    exact Finset.prod_congr rfl fun j _ => Finset.prod_ite_eq_of_mem _ _ _ hrm
  have ha : (∏ j ∈ Finset.range lam.length, ∏ i ∈ Finset.range lam.length,
      if r = j then above μ lam r i else 1) =
      ∏ i ∈ Finset.range lam.length, above μ lam r i := by
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_ite_eq_of_mem _ _ _ hrm
  rw [hb, ha, ← Finset.prod_mul_distrib, Finset.prod_filter]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro i _
  by_cases hg : stripRow μ lam i
  · rcases lt_trichotomy i r with h | h | h
    · simp [above, below, interaction, hg, h, not_lt.mpr h.le]
    · simp [above, below, interaction, h]
    · simp [above, below, interaction, hg, h, not_lt.mpr h.le]
  · simp [above, below, hg]

/-- The interaction product for the chain ending in component `j` is
indexed by all the component intervals. -/
theorem chainRatio_interactions (hn : (KTT.stripCols μ lam).card = n)
    (hs : KTT.IsVerticalStrip μ lam) (j : Fin n) :
    chainRatio hn hs j = (1 - macT) / (1 - macQ) *
      ∏ i : Fin n, ∏ r ∈ Finset.Ico (μ.colLen (compCol μ lam hn i))
          (lam.colLen (compCol μ lam hn i)),
        interaction μ (lam.colLen (compCol μ lam hn j) - 1) r := by
  have hj := ff_lt_ee hn j
  have hr := rowLen_of_comp hn hs (a := j) (r := lam.colLen (compCol μ lam hn j) - 1)
    (by omega) (by omega)
  have hρ : ∀ i, (rho hn hs j).rowLen i =
      if i = lam.colLen (compCol μ lam hn j) - 1 then
        μ.rowLen (lam.colLen (compCol μ lam hn j) - 1) else lam.rowLen i := by
    intro i
    rw [rho_rowLen, hr.1]
  rw [chainRatio, pieri_interactions hs (rho_le hn hs j) (hr.2.trans (by rw [hr.1])) hρ,
    mul_div_cancel_left₀ _ (vPieriCoeff_ne_zero hs), ← prod_stripRows hn hs]
  rfl

end UnionCorr.Hook21Mac
