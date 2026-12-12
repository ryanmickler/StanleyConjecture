import StanleyConj.Hook21MacFamily
import StanleyConj.SchurPieri

/-!
# Schur multiplicities for the input `(2,1^k)`

Two applications of the Schur Pieri rule count intermediate partitions. If
`λ/μ` is a vertical strip, subtract one for the column term in the hook identity.
Otherwise the last box is forced by any row growing by two boxes. This identifies
the exact range of multiplicities at least two in the hook problem.

We use I. G. Macdonald, [*Symmetric Functions and Hall Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=84),
2nd ed. (1995), I (3.9), (4.8) and (5.17), via `SchurFacts` and `SchurPieri`.
-/

open YoungDiagram SymFun SchurFacts

noncomputable section

namespace UnionCorr.Hook21

open Classical

/-- Adding a box to a column gives the hook and the next column.
Consequently `s_{(2,1^k)} = e_{k+1} e_1 - e_{k+2}`. -/
theorem schur_hook21 (k : ℕ) :
    (schur (hook21 k) : SymFun ℚ) = eFun (k + 1) * eFun 1 - eFun (k + 2) := by
  have hp := macdonald1995_i_eq_5_17_schur_pieri_e (rect 1 (k + 1)) 1
  rw [vStrips_rect_one_one, Finset.sum_pair (hook21_ne_rect_one k),
    macdonald1995_i_eq_3_9_schur_column_eq_e, macdonald1995_i_eq_3_9_schur_column_eq_e] at hp
  rw [hp, add_sub_cancel_right]

/-- The Hall pairing is additive in a finite sum in its first argument. -/
private theorem hall_sum {ι : Type*} (s : Finset ι) (f : ι → SymFun ℚ) (g : SymFun ℚ) :
    hallForm (∑ i ∈ s, f i) g = ∑ i ∈ s, hallForm (f i) g := by
  simpa only [one_smul, one_mul] using hallForm_sum_smul_left s (fun _ => 1) f g

/-- A single vertical Pieri step has coefficient one on its support. -/
private theorem hall_pieri (μ lam : YoungDiagram) (r : ℕ) :
    hallForm (schur μ * eFun r : SymFun ℚ) (schur lam) =
      if lam ∈ vStrips μ r then 1 else 0 := by
  rw [macdonald1995_i_eq_5_17_schur_pieri_e, hall_sum]
  simp [macdonald1995_i_eq_4_8_schur_orthonormal]

/-- Count the vertical `(k+1)`-strip intermediates that leave one box,
then subtract one exactly when `λ/μ` is itself a vertical `(k+2)`-strip. -/
theorem lrCoeff_hook21 (μ lam : YoungDiagram) (k : ℕ) :
    lrCoeff μ (hook21 k) lam =
      (∑ ρ ∈ vStrips μ (k + 1), if lam ∈ vStrips ρ 1 then (1 : ℚ) else 0) -
        if lam ∈ vStrips μ (k + 2) then 1 else 0 := by
  rw [lrCoeff_eq_hallForm, schur_hook21, mul_sub, ← mul_assoc, hallForm, diagForm_sub_left,
    ← hallForm, ← hallForm, hall_pieri μ lam (k + 2),
    macdonald1995_i_eq_5_17_schur_pieri_e, Finset.sum_mul, hall_sum]
  simp_rw [hall_pieri]

variable {μ lam : YoungDiagram} {k : ℕ}

/-- For a vertical strip, the possible last boxes are in bijection with
the active columns. The column term reduces the multiplicity by one. -/
theorem lrCoeff_hook21_of_vertical (hv : lam ∈ vStrips μ (k + 2)) :
    lrCoeff μ (hook21 k) lam = ((KTT.stripCols μ lam).card : ℚ) - 1 := by
  obtain ⟨hsz, hs⟩ := (SchurFacts.mem_vStrips_iff _ _ _).mp hv
  rw [lrCoeff_hook21, if_pos hv,
    Hook21Mac.sum_rho (μ := μ) (lam := lam) rfl hs hsz (fun _ => (1 : ℚ))]
  simp

/-- If a row grows by at least two boxes, its second new box must be
the unique box after the intermediate partition. This determines that
partition even without assuming the existence of a Pieri path. -/
private theorem intermediate_cells {ρ : YoungDiagram} {i : ℕ}
    (hi : μ.rowLen i + 1 < lam.rowLen i) (hρ : ρ ∈ vStrips μ (k + 1))
    (hl : lam ∈ vStrips ρ 1) :
    ρ.cells = lam.cells.erase (i, μ.rowLen i + 1) := by
  obtain ⟨_, _, hrow⟩ := (SchurFacts.mem_vStrips_iff _ _ _).mp hρ
  obtain ⟨hsz, hle, _⟩ := (SchurFacts.mem_vStrips_iff _ _ _).mp hl
  have hx : (i, μ.rowLen i + 1) ∉ ρ.cells :=
    fun h => (Nat.not_lt_of_le (hrow i)) (mem_iff_lt_rowLen.mp h)
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.subset_erase.mpr ⟨cells_subset_iff.mpr hle, hx⟩
  · rw [Finset.card_erase_of_mem (show (i, μ.rowLen i + 1) ∈ lam.cells from
      mem_iff_lt_rowLen.mpr hi)]
    unfold YoungDiagram.size at hsz
    omega

/-- Outside a vertical strip there is at most one intermediate partition,
so the Schur multiplicity is zero or one. This includes mismatched sizes. -/
theorem lrCoeff_hook21_of_not_vertical (hv : lam ∉ vStrips μ (k + 2)) :
    lrCoeff μ (hook21 k) lam = 0 ∨ lrCoeff μ (hook21 k) lam = 1 := by
  let s := (vStrips μ (k + 1)).filter fun ρ => lam ∈ vStrips ρ 1
  have hcard : s.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro ρ hρ σ hσ
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hρ
    obtain ⟨h₃, h₄⟩ := Finset.mem_filter.mp hσ
    obtain ⟨hs, hm, _⟩ := (SchurFacts.mem_vStrips_iff _ _ _).mp h₁
    obtain ⟨hs', hl, _⟩ := (SchurFacts.mem_vStrips_iff _ _ _).mp h₂
    have hi : ¬ ∀ i, lam.rowLen i ≤ μ.rowLen i + 1 := fun hr =>
      hv ((SchurFacts.mem_vStrips_iff _ _ _).mpr ⟨by omega, hm.trans hl, hr⟩)
    push Not at hi
    obtain ⟨i, hi⟩ := hi
    have e := (intermediate_cells hi h₁ h₂).trans (intermediate_cells hi h₃ h₄).symm
    exact le_antisymm (cells_subset_iff.mp e.le) (cells_subset_iff.mp e.ge)
  have h : lrCoeff μ (hook21 k) lam = (s.card : ℚ) := by
    rw [lrCoeff_hook21, if_neg hv, sub_zero, ← Finset.sum_filter]
    simp [s]
  rcases (show s.card = 0 ∨ s.card = 1 by omega) with hz | ho
  · left; simp [h, hz]
  · right; simp [h, ho]

/-- The Schur coefficient exceeds one exactly on the L-shaped triples
used in the existing Jack proof. -/
theorem one_lt_lrCoeff_hook21_iff :
    1 < lrCoeff μ (hook21 k) lam ↔ Zeta.LShaped μ lam k := by
  by_cases hv : lam ∈ vStrips μ (k + 2)
  · obtain ⟨hs, hr⟩ := (SchurFacts.mem_vStrips_iff _ _ _).mp hv
    rw [lrCoeff_hook21_of_vertical hv, Zeta.LShaped, KTT.IsVerticalStrip,
      and_iff_right hr, and_iff_right hs]
    rw [lt_sub_iff_add_lt, show (1 : ℚ) + 1 = 2 by norm_num]
    norm_cast
  · have hL : ¬ Zeta.LShaped μ lam k := fun h =>
      hv ((SchurFacts.mem_vStrips_iff _ _ _).mpr ⟨h.2.1, h.1⟩)
    rw [iff_false_intro hL, iff_false]
    rcases lrCoeff_hook21_of_not_vertical hv with h | h <;> rw [h] <;> norm_num

/-- Outside the L-shaped case the only possible multiplicities are zero and one.
In the vertical case there is at least one active column since `k + 2 > 0`. -/
theorem lrCoeff_hook21_of_not_lShaped (h : ¬ Zeta.LShaped μ lam k) :
    lrCoeff μ (hook21 k) lam = 0 ∨ lrCoeff μ (hook21 k) lam = 1 := by
  by_cases hv : lam ∈ vStrips μ (k + 2)
  · obtain ⟨hs, hr⟩ := (SchurFacts.mem_vStrips_iff _ _ _).mp hv
    have hlt : (KTT.stripCols μ lam).card < 3 :=
      lt_of_not_ge fun hc => h ⟨hr, hs, hc⟩
    have hp : 0 < (KTT.stripCols μ lam).card := by
      rw [Finset.card_pos, KTT.stripCols, Finset.image_nonempty, Finset.nonempty_iff_ne_empty]
      intro he
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he)
      unfold YoungDiagram.size at hs
      omega
    rw [lrCoeff_hook21_of_vertical hv]
    rcases (show (KTT.stripCols μ lam).card = 1 ∨ (KTT.stripCols μ lam).card = 2 by omega)
      with hc | hc <;> norm_num [hc]
  · exact lrCoeff_hook21_of_not_vertical hv

end UnionCorr.Hook21
