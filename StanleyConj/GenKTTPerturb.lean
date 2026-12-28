import StanleyConj.GenKTTProportion

/-!
# Two-sided column perturbations for the flag argument

In `notes/geometric_ktt/horn_separation.md`, §5, the lengths of the rows of a terminal piece are
varied subject to the size equation (9). Here one perturbation belongs to a column of one of the
three diagrams. It changes the lengths of all rows reaching that column. A change of all output
rows, which are the rows reaching the first output column, restores the size equation. To obtain
integers we first stretch all lengths by a common factor `m`, and we use both signs of the change.

Assume that every tight Horn selection of the piece is proportional. Then both signs give triples
with positive Schur coefficient (`Triple.proportionalSelections.perturb`). Conversely, take any
row sets whose signed sum, inputs minus output, is zero on the piece and at most zero on both
perturbations. They select the same fraction of the rows reaching the given column as of the
output rows (`ColumnPerturbation.proportional_of_tests`).

The support argument uses `StanleySmooth.Horn.horn_criterion`, the formulation of W. Fulton,
*Eigenvalues, invariant factors, highest weights, and Schubert calculus*, arXiv:math/9908012v3,
(10) and Theorems 11–12, cited in `SmoothHornSupport`. The estimates and the deduction for
arbitrary row sets are proved here for the separation argument.
-/

noncomputable section
namespace UnionCorr.KTT

open StanleySmooth StanleySmooth.Horn YoungDiagram Finset

namespace Perturb

/-- The three diagrams of a triple, with indices 0 and 1 for the inputs and 2 for the output. -/
def side (U : Triple) (s : Fin 3) : YoungDiagram := ![U.1, U.2.1, U.2.2] s

/-- The pairs of a side and a column of its diagram. They index the column perturbations for the
simultaneous choice of flags. Columns of equal height in one diagram give the same perturbation
and are listed separately. -/
abbrev Columns (U : Triple) := (s : Fin 3) × Fin ((side U s).rowLen 0)

/-- The number `c` if a row of length `w` reaches the zero-based column `j`, and zero
otherwise. -/
def stepWidth (j c w : ℕ) : ℤ := if j < w then c else 0

/-- The change in length of a row of length `w` on side `t`, for the positive perturbation at
column `j` of side `s`. On side `s` the rows reaching column `j` change by the number of output
rows. Every nonempty output row changes by the height of that column, with a plus sign if `s` is
an input and a minus sign if `s` is the output. If `s` is the output, both changes are made on
that side. -/
def delta (U : Triple) (s : Fin 3) (j : ℕ) (t : Fin 3) (w : ℕ) : ℤ :=
  let a := stepWidth j U.2.2.length w
  let b := stepWidth 0 ((side U s).colLen j) w
  ![if s = 0 then a else 0, if s = 1 then a else 0, if s = 2 then a - b else b] t

/-- A stretch which is large enough for output rank `n`, for every side and column. The quadratic
term bounds the change of a Horn inequality. -/
def scale (n : ℕ) : ℕ := n * n + 4 * n + 1

/-- The total length of the rows of `ρ` with labels in `I`, as an integer. -/
def total (ρ : YoungDiagram) (I : Finset ℕ) : ℤ := ∑ i ∈ I, (ρ.rowLen i : ℤ)

/-- The total length of the selected input rows minus that of the selected output rows, for three
arbitrary row sets. The signs are those of the size equation (9). -/
def gap (U : Triple) (S : Fin 3 → Finset ℕ) : ℤ :=
  total (side U 0) (S 0) + total (side U 1) (S 1) - total (side U 2) (S 2)

/-- The change of `gap` under the positive perturbation at column `j` of side `s` (see
`RowFormula.gap_eq`). It is a cross product comparing the fraction of rows selected in that column
with the fraction selected in the first output column. The sign is reversed if `s` is the output.
It vanishes when the two fractions agree. -/
def change (U : Triple) (s : Fin 3) (j : ℕ) (S : Fin 3 → Finset ℕ) : ℤ :=
  let a : ℤ := (U.2.2.length : ℤ) * (subRows (side U s) (S s)).colLen j
  let b : ℤ := ((side U s).colLen j : ℤ) * (subRows U.2.2 (S 2)).colLen 0
  if s = 2 then b - a else a - b

/-- The triple `V` is the perturbation of `U` with stretch `m` and sign `ε` at column `j` of side
`s`: on each side `t`, a row of length `w` in `U` has length `m * w + ε * delta U s j t w` in `V`.
The formula is required for every row, including the padded zero rows. -/
def RowFormula (U V : Triple) (s : Fin 3) (j m : ℕ) (ε : ℤ) : Prop :=
  ∀ (t : Fin 3) (i : ℕ), ((side V t).rowLen i : ℤ) =
    (m : ℤ) * (side U t).rowLen i + ε * delta U s j t ((side U t).rowLen i)

variable {U V : Triple} {s : Fin 3} {j m : ℕ} {ε : ℤ}

/-- The height in a selected diagram counts the nonzero steps. -/
private theorem sum_stepWidth (ρ : YoungDiagram) (I : Finset ℕ) (j c : ℕ) :
    (∑ i ∈ I, stepWidth j c (ρ.rowLen i)) = (c : ℤ) * (subRows ρ I).colLen j := by
  rw [colLen_subRows, inter_comm, ← filter_mem_eq_inter, card_filter]
  simp only [stepWidth, TanChar.lt_rowLen_iff, mem_range, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, mul_sum, mul_ite, mul_one, mul_zero]

/-- For any three row sets, the signed sum on `V` is `m` times that on `U` plus `ε` times
`change`. The row sets need not come from a Horn index or an incidence plane. -/
theorem RowFormula.gap_eq (hv : RowFormula U V s j m ε) (S : Fin 3 → Finset ℕ) :
    gap V S = (m : ℤ) * gap U S + ε * change U s j S := by
  have ht (t : Fin 3) : total (side V t) (S t) =
      (m : ℤ) * total (side U t) (S t) +
        ε * ∑ i ∈ S t, delta U s j t ((side U t).rowLen i) := by
    simp only [total, hv t, sum_add_distrib, mul_sum]
  unfold gap
  rw [ht, ht, ht]
  fin_cases s <;> simp [delta, change, side, sum_sub_distrib, sum_stepWidth] <;> ring

/-- All three original diagrams fit in the output rank, including
when one input is empty. -/
private theorem fits (hu : U.proportionalSelections) (t : Fin 3) :
    (side U t).length ≤ U.2.2.length := by
  obtain ⟨ha, hb⟩ := Isospectral.diagrams_le_of_onUnion hu.2.1 hu.2.2.1
  fin_cases t
  · exact length_le_of_le ha
  · exact length_le_of_le hb
  · exact le_rfl

/-- Every column step has size at most the output rank. -/
private theorem height_le (hu : U.proportionalSelections) (s : Fin 3) (j : ℕ) :
    (side U s).colLen j ≤ U.2.2.length :=
  ((side U s).colLen_anti 0 j (Nat.zero_le j)).trans (fits hu s)

/-- An increasing integral transformation of widths fixing zero gives
a diagram of the same length, with the formula valid on all indices. -/
private theorem realize (ρ : YoungDiagram) (f : ℕ → ℤ) (hz : f 0 = 0) (hf : StrictMono f) :
    ∃ σ : YoungDiagram, σ.length = ρ.length ∧ ∀ i, (σ.rowLen i : ℤ) = f (ρ.rowLen i) := by
  let g (i : Fin ρ.length) := (f (ρ.rowLen i)).toNat
  have hg : Antitone g := fun i k h => Int.toNat_le_toNat (hf.monotone (ρ.rowLen_anti i k h))
  have hrow (i : ℕ) : ((ofAntitone g hg).rowLen i : ℤ) = f (ρ.rowLen i) := by
    by_cases hi : i < ρ.length
    · rw [show (ofAntitone g hg).rowLen i = g ⟨i, hi⟩ from rowLen_ofAntitone g hg ⟨i, hi⟩]
      exact Int.toNat_of_nonneg (hz ▸ hf.monotone (Nat.zero_le _))
    · have hle := Nat.le_of_not_lt hi
      rw [rowLen_eq_zero_of_length_le ((length_ofAntitone_le g hg).trans hle),
        rowLen_eq_zero_of_length_le hle, hz, Nat.cast_zero]
  refine ⟨_, le_antisymm (length_ofAntitone_le g hg) ?_, hrow⟩
  by_contra! h
  have hp : 0 < ρ.rowLen (ofAntitone g hg).length := (TanChar.lt_rowLen_iff _ _ _).mpr h
  have hgt := hf hp
  rw [hz, ← hrow, rowLen_eq_zero_of_length_le le_rfl] at hgt
  exact (lt_irrefl (0 : ℤ)) hgt

/-- Both signs preserve the strict ordering of distinct widths once
the common stretch dominates the two changes of either width. -/
private theorem realize_side (hu : U.proportionalSelections) (s : Fin 3) (j : ℕ)
    (hm : scale U.2.2.length ≤ m) (he : ε = 1 ∨ ε = -1) (t : Fin 3) :
    ∃ σ : YoungDiagram, σ.length = (side U t).length ∧ ∀ i, (σ.rowLen i : ℤ) =
      (m : ℤ) * (side U t).rowLen i + ε * delta U s j t ((side U t).rowLen i) := by
  refine realize _ (fun w => (m : ℤ) * w + ε * delta U s j t w) ?_ ?_
  · fin_cases t <;> simp [delta, stepWidth]
  · have hd (w : ℕ) : -(2 * (U.2.2.length : ℤ)) ≤ ε * delta U s j t w ∧
        ε * delta U s j t w ≤ 2 * (U.2.2.length : ℤ) := by
      have := height_le hu s j
      rcases he with rfl | rfl <;> fin_cases t <;>
        simp [delta, stepWidth] <;> split_ifs <;> omega
    intro a b hab
    have hle := Nat.mul_le_mul_left m hab
    rw [Nat.mul_succ] at hle
    have hl : (m : ℤ) * a + m ≤ (m : ℤ) * b := by exact_mod_cast hle
    have := hd a
    have := hd b
    unfold scale at hm
    dsimp only
    omega

/-- The full set of rows of a diagram counts each column at its
original height. Extra zero rows have no effect. -/
private theorem height_full (ρ : YoungDiagram) {n : ℕ} (hn : ρ.length ≤ n) (j : ℕ) :
    (subRows ρ (range n)).colLen j = ρ.colLen j := by
  rw [colLen_subRows, inter_eq_left.mpr (range_subset_range.mpr
    ((ρ.colLen_anti 0 j (Nat.zero_le _)).trans hn)), card_range]

/-- The total signed change is zero. This is the constraint (9)
on the three sets of length classes. -/
private theorem change_full (hu : U.proportionalSelections) (s : Fin 3) (j : ℕ) :
    change U s j (fun _ => range U.2.2.length) = 0 := by
  unfold change
  simp only [height_full _ (fits hu s), height_full U.2.2 le_rfl]
  change (if s = 2 then _ else _) = _
  split <;> rw [sub_eq_zero, mul_comm] <;> rfl

/-- Within a common padding bound, the full row test is the size equation. -/
private theorem gap_full {n : ℕ} (hfit : ∀ t, (side V t).length ≤ n) :
    gap V (fun _ => range n) = 0 ↔ V.2.2.size = V.1.size + V.2.1.size := by
  have ht (t : Fin 3) : total (side V t) (range n) = ((side V t).size : ℤ) := by
    rw [size_eq_sum_range _ (hfit t), Nat.cast_sum]
    rfl
  unfold gap
  rw [ht, ht, ht, sub_eq_zero, ← Nat.cast_add, Int.natCast_inj, eq_comm]
  rfl

/-- A diagram selected by any row set has no more cells in a column
than the original diagram. -/
private theorem height_subRows_le (ρ : YoungDiagram) (I : Finset ℕ) (j : ℕ) :
    (subRows ρ I).colLen j ≤ ρ.colLen j := by
  rw [colLen_subRows]
  exact (card_le_card (inter_subset_left (s₁ := range (ρ.colLen j)) (s₂ := I))).trans
    (card_range _).le

/-- The two terms of the change are each between zero and `n²`.
Consequently any strict integral Horn inequality has enough slack
after the common stretch, independently of the chosen column. -/
private theorem change_bound (hu : U.proportionalSelections) (s : Fin 3) (j : ℕ)
    (S : Fin 3 → Finset ℕ) (he : ε = 1 ∨ ε = -1) :
    -((U.2.2.length * U.2.2.length : ℕ) : ℤ) ≤ ε * change U s j S := by
  have ha := Nat.mul_le_mul_left U.2.2.length
    ((height_subRows_le _ (S s) _).trans (height_le hu s j))
  have hb := Nat.mul_le_mul (height_le hu s j)
    (show (subRows U.2.2 (S 2)).colLen 0 ≤ U.2.2.length from height_subRows_le _ _ _)
  unfold change
  rcases he with rfl | rfl <;>
    simp only [← Nat.cast_mul, one_mul, neg_mul] <;> split <;> omega

/-- The ordered Horn indices, viewed as three ordinary row sets. -/
private def hornSets (k : ℕ) (α β γ : YoungDiagram) : Fin 3 → Finset ℕ :=
  ![hornSelection k α, hornSelection k β, hornSelection k γ]

/-- The total length of the rows in a Horn selection is `width`. The rows of a Horn index are
distinct. -/
private theorem total_horn (k : ℕ) (ρ α : YoungDiagram) :
    total ρ (hornSelection k α) = (width k ρ α : ℤ) := by
  rw [total, hornSelection, sum_image (rows_strictAnti k α).injective.injOn,
    width, Nat.cast_sum]

/-- Evaluation of the signed sum on a Horn index. -/
private theorem gap_horn (V : Triple) (k : ℕ) (α β γ : YoungDiagram) :
    gap V (hornSets k α β γ) = (width k V.1 α : ℤ) + width k V.2.1 β - width k V.2.2 γ := by
  simp [gap, side, hornSets, total_horn]

/-- Proportionality makes the change of every tight Horn sum vanish.
The first output column contains every output index. -/
private theorem change_tight (hu : U.proportionalSelections) (s : Fin 3) (j : ℕ)
    {k : ℕ} {α β γ : YoungDiagram} (hi : Indices k U.2.2.length α β γ)
    (ht : width k U.2.2 γ = width k U.1 α + width k U.2.1 β) :
    change U s j (hornSets k α β γ) = 0 := by
  have hp := hu.2.2.2 hi ht j
  have hc : U.2.2.length * (subRows (side U s) (hornSets k α β γ s)).colLen j =
      k * (side U s).colLen j := by
    simp only [selectedHeight_eq_colLen] at hp
    fin_cases s
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2
  have hz : (subRows U.2.2 (hornSets k α β γ 2)).colLen 0 = k :=
    (selectedHeight_eq_colLen k U.2.2 γ 0).symm.trans (selectedHeight_output_zero hi)
  simp only [change, hz, ← Nat.cast_mul, hc, Nat.mul_comm k, sub_self, ite_self]

/-- Tight inequalities stay equalities and strict inequalities remain
valid for both signs. Only the starting point uses proportionality. -/
private theorem perturbed_horn (hu : U.proportionalSelections)
    (hm : scale U.2.2.length ≤ m) (he : ε = 1 ∨ ε = -1)
    (hv : RowFormula U V s j m ε) {k : ℕ} {α β γ : YoungDiagram}
    (hi : Indices k U.2.2.length α β γ) :
    width k V.2.2 γ ≤ width k V.1 α + width k V.2.1 β := by
  have h := hv.gap_eq (hornSets k α β γ)
  rw [gap_horn, gap_horn] at h
  have hw := horn_inequality hu.2.1 hu.2.2.1 hi
  rcases hw.eq_or_lt with ht | ht
  · rw [change_tight hu s j hi ht, ht, Nat.cast_add, sub_self, mul_zero, mul_zero] at h
    omega
  · have hl : (1 : ℤ) ≤ (width k U.1 α : ℤ) + width k U.2.1 β - width k U.2.2 γ := by omega
    have ha := mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg m)
    rw [mul_one] at ha
    have hb := change_bound hu s j (hornSets k α β γ) he
    unfold scale at hm
    omega

end Perturb

open Perturb

/-- The triple `V` is a perturbation of `U` with stretch `m` and sign `ε` at column `j` of side
`s`, has the same three numbers of rows as `U`, matching sizes and positive Schur coefficient. The
sign `ε` is `1` or `-1` in the applications. -/
structure ColumnPerturbation (U V : Triple) (s : Fin 3) (j m : ℕ) (ε : ℤ) : Prop where
  /-- Every row, including the padded zero rows, has the length given by `RowFormula`. -/
  rows : RowFormula U V s j m ε
  /-- The number of nonempty rows on each side is unchanged. -/
  lengths : ∀ t, (side V t).length = (side U t).length
  /-- The perturbed diagrams satisfy the signed total size equation. -/
  size : V.2.2.size = V.1.size + V.2.1.size
  /-- The perturbed Schur coefficient is positive. -/
  positive : 0 < lrCoeff V.1 V.2.1 V.2.2

variable {U V P M : Triple} {s : Fin 3} {j m : ℕ} {ε : ℤ}

/-- The monomial point of a perturbation lies on the union correspondence, because its Schur
coefficient is positive. The flag tests need only the field `ColumnPerturbation.positive`. -/
theorem ColumnPerturbation.onU (hv : ColumnPerturbation U V s j m ε) : V.OnU :=
  onUnion_of_lrCoeff hv.size hv.positive.ne'

/-- Let `U` have proportional selections and `n` output rows. For every column of every side, both
signs and every stretch `m ≥ scale n`, there is a perturbation with positive Schur coefficient.
Tight Horn inequalities stay equalities by proportionality, and strict ones stay valid because of
the stretch. The Horn criterion applies at rank `n` because the numbers of rows are unchanged. -/
theorem Triple.proportionalSelections.perturb_sign (hu : U.proportionalSelections)
    (s : Fin 3) (j : ℕ) (hm : scale U.2.2.length ≤ m) (he : ε = 1 ∨ ε = -1) :
    ∃ V, ColumnPerturbation U V s j m ε := by
  obtain ⟨μ, hlμ, hμ⟩ := realize_side hu s j hm he 0
  obtain ⟨ν, hlν, hν⟩ := realize_side hu s j hm he 1
  obtain ⟨lam, hll, hl⟩ := realize_side hu s j hm he 2
  let V : Triple := (μ, ν, lam)
  have hv : RowFormula U V s j m ε := by
    intro t
    fin_cases t
    · exact hμ
    · exact hν
    · exact hl
  have hlen (t : Fin 3) : (side V t).length = (side U t).length := by
    fin_cases t
    · exact hlμ
    · exact hlν
    · exact hll
  have hfit (t : Fin 3) : (side V t).length ≤ U.2.2.length := (hlen t).trans_le (fits hu t)
  have hs : V.2.2.size = V.1.size + V.2.1.size := by
    apply (gap_full hfit).mp
    rw [hv.gap_eq, (gap_full (fits hu)).mpr hu.2.1, change_full hu, mul_zero, mul_zero, zero_add]
  have hc : 0 < lrCoeff V.1 V.2.1 V.2.2 :=
    (horn_criterion (Horn.length_pos hu.1) (hfit 0) (hfit 1) (hfit 2) hs).mpr
      fun hi => perturbed_horn hu hm he hv hi
  exact ⟨V, hv, hlen, hs, hc⟩

/-- **Two-sided perturbation for §5, (9).** For every column of every side and every stretch
`m ≥ scale U.2.2.length`, both signs give supported triples. The stretch `m = scale U.2.2.length`
works for all sides and columns. -/
theorem Triple.proportionalSelections.perturb (hu : U.proportionalSelections)
    (s : Fin 3) (j : ℕ) (hm : scale U.2.2.length ≤ m) :
    ∃ P M, ColumnPerturbation U P s j m 1 ∧ ColumnPerturbation U M s j m (-1) := by
  obtain ⟨P, hp⟩ := hu.perturb_sign s j hm (Or.inl rfl)
  obtain ⟨M, hn⟩ := hu.perturb_sign s j hm (Or.inr rfl)
  exact ⟨P, M, hp, hn⟩

/-- Two families of supported triples, indexed by the columns of the three diagrams, which give
the perturbations of signs `1` and `-1` at the common stretch `scale U.2.2.length`. They are used
in the simultaneous choice of flags in §5. -/
theorem Triple.proportionalSelections.perturb_family (hu : U.proportionalSelections) :
    ∃ P M : Columns U → Triple, ∀ c,
      ColumnPerturbation U (P c) c.1 c.2 (scale U.2.2.length) 1 ∧
      ColumnPerturbation U (M c) c.1 c.2 (scale U.2.2.length) (-1) := by
  choose P M h using fun c : Columns U => hu.perturb c.1 c.2 le_rfl
  exact ⟨P, M, h⟩

namespace ColumnPerturbation

/-- If three row sets have equal signed sums on the two perturbations at column `j` of side `s`,
then they select the same fraction of the rows reaching that column as of the output rows. The
selected output rows are counted by the first column of the selected output diagram, so the output
row set may contain labels of padded zero rows. -/
theorem height_balance_of_gap_eq (hp : ColumnPerturbation U P s j m 1)
    (hm : ColumnPerturbation U M s j m (-1)) (S : Fin 3 → Finset ℕ)
    (he : gap P S = gap M S) :
    U.2.2.length * (subRows (side U s) (S s)).colLen j =
      (subRows U.2.2 (S 2)).colLen 0 * (side U s).colLen j := by
  rw [hp.rows.gap_eq, hm.rows.gap_eq, one_mul, neg_one_mul] at he
  have hc : change U s j S = 0 := by omega
  simp only [change, ← Nat.cast_mul] at hc
  rw [Nat.mul_comm ((subRows U.2.2 (S 2)).colLen 0)]
  split at hc <;> omega

/-- The conclusion of `height_balance_of_gap_eq` with the number of selected output rows written
as the cardinality of `S 2`. This requires the labels in `S 2` to be those of nonempty output
rows. The input sets may contain labels of padded zero rows. -/
theorem proportional_of_gap_eq (hp : ColumnPerturbation U P s j m 1)
    (hm : ColumnPerturbation U M s j m (-1)) (S : Fin 3 → Finset ℕ)
    (hb : S 2 ⊆ range U.2.2.length) (he : gap P S = gap M S) :
    U.2.2.length * (subRows (side U s) (S s)).colLen j =
      (S 2).card * (side U s).colLen j := by
  change S 2 ⊆ range (U.2.2.colLen 0) at hb
  rw [hp.height_balance_of_gap_eq hm S he, colLen_subRows, inter_eq_right.mpr hb]

/-- Suppose the signed sum of three row sets is zero on `U` and at most zero on both
perturbations, as given by (7). Then the row sets select the fraction `(S 2).card / U.2.2.length`
of the rows reaching column `j` of side `s`. They need not form a Horn index. -/
theorem proportional_of_tests (hp : ColumnPerturbation U P s j m 1)
    (hm : ColumnPerturbation U M s j m (-1)) (S : Fin 3 → Finset ℕ)
    (hb : S 2 ⊆ range U.2.2.length) (he : gap U S = 0)
    (hP : gap P S ≤ 0) (hM : gap M S ≤ 0) :
    U.2.2.length * (subRows (side U s) (S s)).colLen j =
      (S 2).card * (side U s).colLen j := by
  apply hp.proportional_of_gap_eq hm S hb
  rw [hp.rows.gap_eq, he, mul_zero, zero_add, one_mul] at hP ⊢
  rw [hm.rows.gap_eq, he, mul_zero, zero_add, neg_one_mul] at hM ⊢
  omega

/-- Suppose the signed sum of three row sets is zero on `U` and, for every column of every side,
at most zero on two perturbations of opposite signs. Then the selected rows are the fraction
`(S 2).card / U.2.2.length` of the rows in every column of each diagram. In the resulting
`ProportionalRowSplit` they form the second factor and the complementary rows the first. -/
theorem proportionalRowSplit_of_tests (S : Fin 3 → Finset ℕ)
    (hb : S 2 ⊆ range U.2.2.length) (he : gap U S = 0)
    (ht : ∀ (t : Fin 3) (c : ℕ), c < (side U t).rowLen 0 →
      ∃ (p : ℕ) (Y Z : Triple), ColumnPerturbation U Y t c p 1 ∧
        ColumnPerturbation U Z t c p (-1) ∧ gap Y S ≤ 0 ∧ gap Z S ≤ 0) :
    ProportionalRowSplit U (fac2 U.1 U.2.1 U.2.2 (S 0) (S 1) (S 2))
      (fac1 U.1 U.2.1 U.2.2 (S 0) (S 1) (S 2)) (S 2).card U.2.2.length := by
  have h (t : Fin 3) (c : ℕ) :
      U.2.2.length * (subRows (side U t) (S t)).colLen c =
        (S 2).card * (side U t).colLen c := by
    by_cases hc : c < (side U t).rowLen 0
    · obtain ⟨p, Y, Z, hY, hZ, hy, hz⟩ := ht t c hc
      exact hY.proportional_of_tests hZ S hb he hy hz
    · rw [TanChar.lt_rowLen_iff] at hc
      have hz := Nat.eq_zero_of_not_pos hc
      have hs := Nat.eq_zero_of_le_zero ((height_subRows_le _ (S t) _).trans hz.le)
      rw [hs, hz, Nat.mul_zero, Nat.mul_zero]
  refine ⟨fun j => ⟨?_, h 0 j⟩, fun j => ⟨?_, h 1 j⟩, fun j => ⟨?_, h 2 j⟩⟩ <;>
    simp only [fac1, fac2, add_comm, colLen_subRows_add]

end ColumnPerturbation

end UnionCorr.KTT
