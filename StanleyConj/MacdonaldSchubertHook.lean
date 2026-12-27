import StanleyConj.MacdonaldSchubertHorizontal
import StanleyConj.MacdonaldSchubertSupport

/-!
# Support of the individual Schubert contributions for a hook

Our *Individual Schubert contributions for a hook input*, 23 December 2026
(unpublished), Theorem 1, first sentence, "Positions and support". We use the
ordered definition, without the identification with fillings. The triangular
argument applies Macdonald, *Symmetric Functions and Hall Polynomials*, second
edition (1995), VI (4.9) and (6.24)(iv), pp. 323 and 340-341. For the lower bound
we use the general first-column expansion instead of deleting inactive rows.
-/

noncomputable section
open scoped Classical
open Finset YoungDiagram UnionCorr MacdonaldFlow
namespace SymFun.HookRibbon
open ColumnSplit ColumnSplit.Schubert SymFun.HookRibbon.Dilation

variable {n a b : ℕ} {μ ρ lam : YoungDiagram} {P : YoungDiagram → SymFun QQt}

/-- A vertical strip on a nonempty row gives one of the two consecutive
hooks, according as the bottom row is unchanged or grows. -/
theorem hook_of_vertical_row (h : ρ ∈ vStrips (rect (a+1) 1) (b+1)) :
    ρ = hookShape a (b+1) ∨ ρ = hookShape (a+1) b := by
  obtain ⟨hs,hm,hv⟩ := (SchurFacts.mem_vStrips_iff _ _ _).mp h
  rw [PairForm.size_rect] at hs
  have hlo := EnumerativeCombinatorics.rowLen_le_rowLen_of_le hm 0
  have hhi := hv 0
  simp only [rowLen_rect, Nat.zero_lt_one, ↓reduceIte] at hlo hhi
  have hl : 0 < ρ.colLen 0 := mem_iff_lt_colLen.mp
    (show (0,0) ∈ ρ from mem_iff_lt_rowLen.mpr (by omega))
  have he : ρ = hookShape (ρ.rowLen 0 - 1) (ρ.colLen 0 - 1) := by
    apply SetLike.ext
    rintro ⟨i,j⟩
    rw [mem_hookShape_pair]
    have hu := hv i
    rw [rowLen_rect] at hu
    by_cases hi : i = 0
    · subst i; rw [mem_iff_lt_rowLen]; omega
    rw [ite_eq_right (by omega)] at hu
    by_cases hj : j = 0
    · subst j; rw [mem_iff_lt_colLen]; omega
    rw [mem_iff_lt_rowLen]; omega
  have hw := congrArg YoungDiagram.size he
  rw [size_hookShape] at hw
  rcases hlo.eq_or_lt with ht|ht
  · left; exact he.trans (by congr 1 <;> omega)
  right; exact he.trans (by congr 1 <;> omega)

/-- The product defining the vertical Pieri coefficient is nonzero
over the generic plane even before imposing strip membership. -/
theorem vertical_strip_coeff_ne (μ lam : YoungDiagram) :
    vPieriCoeff μ lam ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun k _ => prod_ne_zero_iff.mpr fun i hi => ?_
  obtain ⟨hi,he,hk⟩ := mem_filter.mp hi
  have ht := mem_range.mp hi
  have hh := lam.rowLen_anti _ _ ht.le
  refine div_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_)
  all_goals apply one_sub_macQ_pow_mul_macT_pow_ne_zero; omega

/-- A shifted row times the integral input adds a horizontal strip. -/
theorem shifted_row_strip (hp : IsMacdonaldP macQ macT P) {k : ℕ} (hk : k ≤ n)
    (h : Appears lam (shiftOp macQ (slots n k) (toPoly n (P (rect (a+1) 1))) *
      toPoly n (macJ macQ macT P μ))) :
    lam ∈ hStrips μ (lam.size - μ.size) := by
  rw [macdonald1995_vi_eq_4_9_one_row_holds P hp, map_smul, map_smul, smul_mul_assoc] at h
  exact h.of_smul.horizontal hp hk

/-- If a shifted hook contributes at an ordered output, some horizontal
strip followed by a vertical strip of size at most the leg gives that
output. The induction only needs the support of the two Pieri terms. -/
theorem shifted_hook_path (hp : IsMacdonaldP macQ macT P) {k : ℕ} (hk : k ≤ n)
    (h : Appears lam (shiftOp macQ (slots n k) (toPoly n (P (hookShape a b))) *
      toPoly n (macJ macQ macT P μ))) :
    ∃ ρ j, ρ ∈ hStrips μ (ρ.size - μ.size) ∧ lam ∈ vStrips ρ j ∧ j ≤ b := by
  induction b generalizing a with
  | zero =>
    have he : hookShape a 0 = rect (a+1) 1 := by
      apply SetLike.ext
      rintro ⟨i,j⟩
      rw [mem_hookShape_pair,mem_iff_lt_rowLen,rowLen_rect]
      split <;> omega
    rw [he] at h
    exact ⟨lam,0,shifted_row_strip hp hk h,by simp [SchurFacts.mem_vStrips_iff],le_rfl⟩
  | succ b ih =>
    let R := rect (a+1) 1
    let A := (vStrips R (b+1)).erase (hookShape a (b+1))
    let F := fun σ => shiftOp macQ (slots n k) (toPoly n (P σ)) *
      toPoly n (macJ macQ macT P μ)
    by_cases ht : ∃ σ ∈ A, Appears lam (F σ)
    · obtain ⟨σ,hs,hσ⟩ := ht
      obtain ⟨hne,hv⟩ := mem_erase.mp hs
      have he := (hook_of_vertical_row hv).resolve_left hne
      subst σ
      obtain ⟨ρ,j,hr,hj,hb⟩ := ih hσ
      exact ⟨ρ,j,hr,hj,hb.trans (Nat.le_succ _)⟩
    have hv := hookShape_mem_vStrips a (b+1)
    have hn := vertical_strip_coeff_ne R (hookShape a (b+1))
    have he := macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds P hp R (b+1) (Nat.succ_pos _)
    have hw : Appears lam (shiftOp macQ (slots n k) (toPoly n (P R * eFun (b+1))) *
        toPoly n (macJ macQ macT P μ)) := by
      refine ⟨h.1,fun hz => h.2 ?_⟩
      rw [he, ← sum_erase_add _ _ hv, map_add, map_add, add_mul, map_smul, map_smul,
        smul_mul_assoc, map_sum, map_sum, sum_mul] at hz
      have hz' : OrbitZero (KnopInterp.ydFun n lam)
          (∑ σ ∈ A, vPieriCoeff R σ • F σ) := by
        apply OrbitZero.sum
        intro σ hσ
        apply OrbitZero.smul
        exact by_contra fun hh => ht ⟨σ,hσ,h.1,hh⟩
      simp only [map_smul,smul_mul_assoc] at hz
      apply (orbitZero_smul_iff hn).mp
      intro β hβ
      have hb := hz β hβ
      rw [map_add, hz' β hβ, zero_add] at hb
      exact hb
    rw [mul_comm (P R),map_mul,map_mul,mul_assoc] at hw
    obtain ⟨ρ,hρ,hv'⟩ := hw.elementary
    exact ⟨ρ,_,shifted_row_strip hp hk hρ,hv',le_rfl⟩

/-- The two strip arguments give the occupied-row bounds for a shifted
hook in any alphabet containing the output. -/
theorem rows_of_shifted_hook (hp : IsMacdonaldP macQ macT P) {k : ℕ} (hk : k ≤ n)
    (h : Appears lam (shiftOp macQ (slots n k) (toPoly n (macJ macQ macT P (hookShape a b))) *
      toPoly n (macJ macQ macT P μ))) :
    μ ≤ lam ∧ NoSquare μ lam ∧ b+1 ≤ growingRows μ lam ∧
      growingRows μ lam ≤ b + (starts μ lam).card := by
  have hm := h.contains hp
  obtain ⟨_,_,hμ,hs,ht⟩ := h.vertical_predecessor hp (by rw [Subdivision.length_hookShape]; omega)
  have hl := ht.trans (vertical_le_growingRows hμ hs)
  rw [Subdivision.length_hookShape] at hl
  rw [macJ, map_smul, map_smul, smul_mul_assoc] at h
  obtain ⟨ρ,j,hr,hv,hj⟩ := shifted_hook_path hp hk h.of_smul
  obtain ⟨hn,hb⟩ := HookCut.horizontal_bounds hr hv
  have he := RowFlags.growing_rows_add_edges μ lam
  change growingRows μ lam + skewHEdges μ lam = _ at he
  have := card_starts hn
  exact ⟨hm,hn,hl,by omega⟩

/-- Every nonzero individual contribution with second input
`(a+1,1^b)` requires a union of ribbons with between `b+1` and
`b+p` occupied rows, where `p` counts their starts. -/
theorem rows_of_schubertCoefficient (hp : IsMacdonaldP macQ macT P)
    {S : Finset (Fin lam.length)} (hne : schubertCoefficient hp μ (hookShape a b) lam S ≠ 0) :
    μ ≤ lam ∧ NoSquare μ lam ∧ b+1 ≤ growingRows μ lam ∧
      growingRows μ lam ≤ b + (starts μ lam).card := by
  obtain ⟨_,hk,h⟩ := exists_prefix_of_ne hp hne
  exact rows_of_shifted_hook hp hk h

/-- The support statement at the start of Theorem 1 in *Individual Schubert
contributions for a hook input* (unpublished) for the ordered formula. -/
theorem individualHookSupport_holds (hp : IsMacdonaldP macQ macT P) :
    IndividualHookSupport hp :=
  fun _ _ _ _ _ _ h => rows_of_schubertCoefficient hp h

/-- Outside Schur support each position gives zero individually.
The degree test also excludes mismatched sizes. -/
theorem schubertCoefficient_zero_of_not_supported (hp : IsMacdonaldP macQ macT P)
    (hn : ¬ SchurSupported μ (hookShape a b) lam) (S : Finset (Fin lam.length)) :
    schubertCoefficient hp μ (hookShape a b) lam S = 0 := by
  by_contra he
  obtain ⟨_,hk,h⟩ := exists_prefix_of_ne hp he
  exact hn ((schurSupported_hook_iff_rows (h.size_prefix hp)).mpr (rows_of_shifted_hook hp hk h))

/-- The same vanishing when the hook is the first input. The support
hypothesis uses the same order as the second-input theorem, and the
position set is arbitrary. This does not assert reciprocity of values. -/
theorem schubertCoefficient_zero_of_not_supported_left (hp : IsMacdonaldP macQ macT P)
    (hn : ¬ SchurSupported μ (hookShape a b) lam) (S : Finset (Fin lam.length)) :
    schubertCoefficient hp (hookShape a b) μ lam S = 0 := by
  by_contra he
  obtain ⟨_,hk,h⟩ := exists_prefix_left_of_ne hp he
  exact hn ((schurSupported_hook_iff_rows (h.size_prefix hp)).mpr (rows_of_shifted_hook hp hk h))

end SymFun.HookRibbon
