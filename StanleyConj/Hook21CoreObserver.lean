import StanleyConj.Hook21MacKLink
import StanleyConj.ZetaLinkSign

/-!
# The equivariant observer factor at the zeta characters

At the core `core(T) = (δ_C, (2, 1^{C-1}); δ_{C+1})` of the family `ν = (2, 1^k)`, `n = C + 1`,
the tangent space of the union correspondence is cut out of the product of the three Hilbert
scheme tangent spaces by `C` linear equations, of plane weights `ε₁`, `ε₂` and `(r + 1) ε₂`,
`r = 1, …, C - 2` (`union_correspondence_note.tex`, version of 7 December 2026, Corollary 6.3 (ii);
`StairTC.stairEq`). The note `notes/geometric_symmetries/equivariant_macdonald.md`, §6.3, gives
these equations the characters `ε₁`, `ε₂` and `-χ_r` of the torus of `Y_n` times the plane torus,
with `χ_r := t_00 - ε₁ - (r + 1) ε₂`. Their Euler product is the equivariant observer factor
`O(ζ) := (1 - e^{ε₁}) (1 - e^{ε₂}) ∏_r (1 - e^{-χ_r})`.

This file computes these characters at the zeta characters `ζ_T` of an L-shaped triple `T`:

* `zetaHom_tt_zero_sub`: `ζ_T(χ_r) = -(v_0 + r) ε₂`, with `v_0` the number of boxes of `λ/μ` in
  the first strip column (`v0`);
* `neg_chi_zeta_eq_lW`: for `1 ≤ r ≤ n - 3`, `ζ_T(-χ_r)` is the weight `-L_b` (`lW`) of the
  observer box `b_r = (nuBRow r, 0)` of `ν`, so the characters of the linear equations of the
  core specialize to the observer weights of `extWeights`;
* `obsChar_zeta_eq`: `O(ζ_T)` is a signed monomial times the observer factor `O_T = obsMac`.

The evaluation of a plane weight `w` is `q^{w₁} t^{-w₂}` (`kFac w = 1 - q^{w₁} t^{-w₂}`), as in
`Hook21MacKChain.lean`. The deduction is ours.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

namespace Zeta

noncomputable section

open Classical MacK Link

variable (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)

/-- `v_0 = ℓ_0 - f_0 + 1` as an integer. -/
theorem v0_eq_lastRow_sub (h0 : 0 < n) :
    (v0 μ lam hn : ℤ) = lastRow μ lam hn ⟨0, h0⟩ - firstRow μ lam hn ⟨0, h0⟩ + 1 := by
  have h := firstRow_le_lastRow μ lam hn ⟨0, h0⟩
  unfold v0 compLen
  simp only [h0, ↓reduceDIte]
  omega

/-- **The character `χ_r` at the zeta characters**: `ζ_T(t_00) - ε₁ - (r + 1) ε₂ = -(v_0 + r) ε₂`.
By `zetaTt`, `ζ_T(t_00) = ε₁ + (f_0 - ℓ_0) ε₂`. -/
theorem zetaHom_tt_zero_sub (h0 : 0 < n) (r : ℤ) :
    zetaHom μ lam hn (tt ⟨0, h0⟩ ⟨0, h0⟩) - wt2 1 (r + 1) = wt2 0 (-((v0 μ lam hn : ℤ) + r)) := by
  rw [zetaTt, wt2_sub, v0_eq_lastRow_sub μ lam hn h0]
  congr 1 <;> ring

/-- The rows and columns of `(2, 1^k)`: rows `1, …, k` have length `1`, and column `0` has length
`k + 1`. -/
theorem hook21_rowLen_of_pos {k i : ℕ} (h1 : 1 ≤ i) (hk : i ≤ k) : (hook21 k).rowLen i = 1 := by
  have h : ∀ j, (i, j) ∈ hook21 k ↔ j < 1 := fun j => by
    rw [← YoungDiagram.mem_cells, StairTC.WeightsAux.mem_hook21]; dsimp only; omega
  rcases lt_trichotomy ((hook21 k).rowLen i) 1 with hlt | heq | hgt
  · exact absurd (YoungDiagram.mem_iff_lt_rowLen.1 ((h _).2 hlt)) (lt_irrefl _)
  · exact heq
  · exact absurd ((h _).1 (YoungDiagram.mem_iff_lt_rowLen.2 hgt)) (lt_irrefl _)

theorem hook21_colLen_zero (k : ℕ) : (hook21 k).colLen 0 = k + 1 := by
  have h : ∀ i, (i, 0) ∈ hook21 k ↔ i < k + 1 := fun i => by
    rw [← YoungDiagram.mem_cells, StairTC.WeightsAux.mem_hook21]; dsimp only; omega
  rcases lt_trichotomy ((hook21 k).colLen 0) (k + 1) with hlt | heq | hgt
  · exact absurd (YoungDiagram.mem_iff_lt_colLen.1 ((h _).2 hlt)) (lt_irrefl _)
  · exact heq
  · exact absurd ((h _).1 (YoungDiagram.mem_iff_lt_colLen.2 hgt)) (lt_irrefl _)

/-- **The characters of the linear equations of the core specialize to the observer weights.** At
an L-shaped triple with `n` strip columns and `1 ≤ r ≤ n - 3`, `ζ_T(-χ_r) = (v_0 + r) ε₂` is the
weight `-L_b` of the box `b_r = (nuBRow r, 0)` of `ν = (2, 1^k)`, which has arm `0` and leg
`v_0 + r - 1`. -/
theorem neg_chi_zeta_eq_lW {k : ℕ} (hL : LShaped μ lam k) (h0 : 0 < n) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ n - 3) :
    -(zetaHom μ lam hn (tt ⟨0, h0⟩ ⟨0, h0⟩) - wt2 1 ((r : ℤ) + 1)) =
      lW (hook21 k) (nuBRow μ lam hn k r, 0) := by
  obtain ⟨hs, hsize, h3⟩ := hL
  rw [hn] at h3
  have hc0 := colLen_lt μ lam hn ⟨0, h0⟩
  have hv0 := v0_eq (μ := μ) (lam := lam) hn h0
  have hge := size_ge hn hs h0
  have hv : 1 ≤ v0 μ lam hn := by omega
  have hk : v0 μ lam hn + n ≤ k + 3 := by omega
  have hrow : 1 ≤ nuBRow μ lam hn k r := by unfold nuBRow; omega
  have hrowk : nuBRow μ lam hn k r ≤ k := by unfold nuBRow; omega
  have harm : (hook21 k).arm (nuBRow μ lam hn k r, 0) = 0 := by
    simp only [YoungDiagram.arm, hook21_rowLen_of_pos hrow hrowk]
  have hleg : ((hook21 k).leg (nuBRow μ lam hn k r, 0) : ℤ) = v0 μ lam hn + r - 1 := by
    unfold YoungDiagram.leg
    rw [hook21_colLen_zero]
    unfold nuBRow
    omega
  rw [zetaHom_tt_zero_sub, lW, harm, hleg, wt2_neg]
  congr 1
  ring

/-- **The equivariant observer factor at the zeta characters** (ours). At every L-shaped triple
with `n` strip columns,

`O(ζ_T) = (1 - q)(1 - t^{-1}) ∏_{r=1}^{n-3} (1 - e^{-χ_r}(ζ_T))`

is a signed monomial times the observer factor `O_T = obsMac`. The factor `1 - t^{-1}` is
`-t^{-1}(1 - t)`, and each `1 - e^{-χ_r}(ζ_T)` is `-t^{-(v_0 + r)}(1 - t^{v_0 + r})`, a signed
monomial times the lower hook of `b_r` (`neg_chi_zeta_eq_lW`, `kFac_lW`). -/
theorem obsChar_zeta_eq {k : ℕ} (hL : LShaped μ lam k) (h0 : 0 < n) :
    ∃ ε i j : ℤ, (ε = 1 ∨ ε = -1) ∧
      kFac (wt2 1 0) * kFac (wt2 0 1) *
          ∏ r ∈ Finset.Icc 1 (n - 3),
            kFac (-(zetaHom μ lam hn (tt ⟨0, h0⟩ ⟨0, h0⟩) - wt2 1 ((r : ℤ) + 1))) =
        ε * macQ ^ i * macT ^ j * obsMac μ lam hn k := by
  have hprod : ∏ r ∈ Finset.Icc 1 (n - 3),
      kFac (-(zetaHom μ lam hn (tt ⟨0, h0⟩ ⟨0, h0⟩) - wt2 1 ((r : ℤ) + 1))) =
        ∏ r ∈ Finset.Icc 1 (n - 3), kFac (lW (hook21 k) (nuBRow μ lam hn k r, 0)) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    rw [neg_chi_zeta_eq_lW μ lam hn hL h0 hr.1 hr.2]
  obtain ⟨m, hm, e⟩ := SignedMono.prod_ratio (Finset.Icc 1 (n - 3))
    (fun r => kFac (lW (hook21 k) (nuBRow μ lam hn k r, 0)))
    (fun r => macLower macQ macT (hook21 k) (nuBRow μ lam hn k r, 0))
    (fun r _ => ⟨_, ⟨-1, _, _, Or.inr rfl, rfl⟩, kFac_lW _ _⟩)
  have hpair : kFac (wt2 1 0) * kFac (wt2 0 1) = -macT⁻¹ * ((1 - macQ) * (1 - macT)) := by
    have ht := macT_ne_zero
    simp only [kFac, wt2, Finsupp.add_apply, Finsupp.single_apply]
    simp
    field_simp
    ring
  have hT : SignedMono (-macT⁻¹) := ⟨-1, 0, -1, Or.inr rfl, by simp⟩
  obtain ⟨ε, i, j, hε, hmono⟩ := hT.mul hm
  refine ⟨ε, i, j, hε, ?_⟩
  rw [hprod, e, hpair, obsMac]
  calc -macT⁻¹ * ((1 - macQ) * (1 - macT)) *
        (m * ∏ r ∈ Finset.Icc 1 (n - 3), macLower macQ macT (hook21 k) (nuBRow μ lam hn k r, 0))
      = (-macT⁻¹ * m) * ((1 - macQ) * (1 - macT) *
          ∏ r ∈ Finset.Icc 1 (n - 3), macLower macQ macT (hook21 k) (nuBRow μ lam hn k r, 0)) := by
        ring
    _ = _ := by rw [hmono]

end

end Zeta

end UnionCorr
