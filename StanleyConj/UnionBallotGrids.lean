import StanleyConj.UnionHorizontalPaths
import StanleyConj.UnionBallotReflection

/-!
# Coordinate flags as interlacing grids

Sections 2–3 of `notes/skew_flag_lr/reflection.md` (29 December 2026).
The row lengths at the successive stages determine the coordinate flag.
Use the same padding bound for the rows and the letters.
-/

noncomputable section
namespace UnionCorr.Horizontal.Ballot
open Finset YoungDiagram SymFun
open scoped Classical

/-- A coordinate flag with the given endpoints and padding. -/
structure Fits (μ lam : YoungDiagram) (n : ℕ) (A : Grid) : Prop extends Interlaces A where
  /-- Initial diagram. -/
  start : ∀ p, A p 0 = μ.rowLen p
  /-- Final diagram, repeated after the last step. -/
  finish : ∀ p j, n ≤ j → A p j = lam.rowLen p
  /-- Zero rows beyond the box. -/
  zero : ∀ p j, n ≤ p → A p j = 0

/-- Flags with prescribed strip sizes, empty for any negative increment. -/
abbrev Fibre (μ lam : YoungDiagram) {n : ℕ} (d : Fin n → ℤ) :=
  {A : Grid // Fits μ lam n A ∧ ∀ i : Fin n, mass A i n = d i}

variable {μ lam : YoungDiagram} {n : ℕ} {A : Grid}

/-- The stage lengths increase with the step index. -/
theorem Fits.mono (h : Fits μ lam n A) (p : ℕ) : Monotone (A p) :=
  monotone_nat_of_le_succ (h.step p)

/-- All row lengths are nonnegative. -/
theorem Fits.nonneg (h : Fits μ lam n A) (p j : ℕ) : 0 ≤ A p j := by
  have hb := h.mono p (Nat.zero_le j)
  rw [h.start] at hb
  omega

/-- Rows of each stage form a diagram. -/
theorem Fits.anti (h : Fits μ lam n A) (j : ℕ) : Antitone (fun p => A p j) :=
  antitone_nat_of_succ_le fun p => (h.step (p+1) j).trans (h.cross p j)

/-- Recover a stage of the skew-module flag. -/
def Fits.shape (h : Fits μ lam n A) (j : ℕ) : YoungDiagram :=
  ofAntitone (fun p : Fin n => (A p j).toNat)
    (fun _ _ hp => Int.toNat_le_toNat (h.anti j (Fin.le_def.mp hp)))

/-- The recovered diagram has the prescribed rows. -/
theorem Fits.rows (h : Fits μ lam n A) (j p : ℕ) :
    ((h.shape j).rowLen p : ℤ) = A p j := by
  unfold shape
  by_cases hp : p < n
  · erw [rowLen_ofAntitone _ _ (⟨p,hp⟩ : Fin n)]
    exact Int.toNat_of_nonneg (h.nonneg p j)
  · erw [rowLen_eq_zero_of_length_le ((length_ofAntitone_le _ _).trans (le_of_not_gt hp)),
      h.zero _ _ (le_of_not_gt hp), Nat.cast_zero]

/-- Grid increments are the successive dimension differences. -/
theorem Fits.total (h : Fits μ lam n A) (j : ℕ) :
    mass A j n = ((h.shape (j+1)).size : ℤ) - (h.shape j).size := by
  have he (i : ℕ) : ∑ p ∈ range n, A p i = ((h.shape i).size : ℤ) := by
    simp_rw [← h.rows i]
    erw [← Nat.cast_sum, sum_range_rowLen_of_length_le (length_ofAntitone_le _ _)]
    rfl
  rw [mass, sum_sub_distrib, he, he]

/-- Row lengths detect inclusion. -/
theorem rows_le (h : ∀ p, (μ.rowLen p : ℤ) ≤ lam.rowLen p) : μ ≤ lam := by
  rintro ⟨p,q⟩ hp
  exact mem_iff_lt_rowLen.mpr ((mem_iff_lt_rowLen.mp hp).trans_le (by exact_mod_cast h p))

/-- Row lengths determine a diagram. -/
theorem rows_eq (h : ∀ p, (μ.rowLen p : ℤ) = lam.rowLen p) : μ = lam :=
  le_antisymm (rows_le fun p => (h p).le) (rows_le fun p => (h p).ge)

/-- Each fibre gives a chain of horizontal strips in the fixed-flag model. -/
def toPath {d : Fin n → ℤ} (a : Fibre μ lam d) :
    Path μ lam (fun i => (d i).toNat) := by
  let h := a.prop.1
  refine ⟨fun j => h.shape j, rows_eq (fun p => (h.rows 0 p).trans (h.start p)), ?_,
    rows_eq (fun p => (h.rows n p).trans (h.finish p n le_rfl))⟩
  intro i
  rw [hStrips, mem_filter, PairForm.mem_partitionsOf]
  change (h.shape (i.val+1)).size = (h.shape i).size + (d i).toNat ∧
    h.shape i ≤ h.shape (i.val+1) ∧ _
  have ht := a.prop.2 i
  have hn : 0 ≤ d i := ht ▸ (sum_nonneg fun p _ => sub_nonneg.mpr (h.step p i) :
    0 ≤ mass a.val i n)
  rw [h.total] at ht
  refine ⟨by omega,rows_le (fun p => by rw [h.rows,h.rows]; exact h.step p i),?_⟩
  intro p
  change (h.shape (i.val+1)).rowLen (p+1) ≤ (h.shape i).rowLen p
  exact_mod_cast (show ((h.shape (i.val+1)).rowLen (p+1) : ℤ) ≤ (h.shape i).rowLen p by
    rw [h.rows,h.rows]; exact h.cross p i)

/-- All increments are nonnegative. -/
theorem nonneg {d : Fin n → ℤ} (a : Fibre μ lam d) (i : Fin n) : 0 ≤ d i := by
  rw [← a.prop.2 i]
  exact sum_nonneg fun p _ => sub_nonneg.mpr (a.prop.1.step p i)

/-- A flag is recovered from its chain, including all padded entries. -/
theorem toPath_inj {d : Fin n → ℤ} : Function.Injective (toPath (μ := μ) (lam := lam) (d := d)) := by
  intro a b he
  apply Subtype.ext
  funext p j
  by_cases hj : j ≤ n
  · have ht : a.prop.1.shape j = b.prop.1.shape j :=
      congrFun (congrArg Subtype.val he) ⟨j,by omega⟩
    rw [← a.prop.1.rows j p, ← b.prop.1.rows j p, ht]
  · rw [a.prop.1.finish p j (by omega), b.prop.1.finish p j (by omega)]

/-- Finiteness follows from that of the fixed flags. -/
instance fibreFinite {d : Fin n → ℤ} : Finite (Fibre μ lam d) :=
  Finite.of_injective _ toPath_inj

/-- Diagram inclusion is monotone on every row. -/
theorem row_mono (h : μ ≤ lam) (p : ℕ) : μ.rowLen p ≤ lam.rowLen p := by
  by_contra! he
  exact lt_irrefl _ (mem_iff_lt_rowLen.mp (h (mem_iff_lt_rowLen.mpr he)))

/-- Every horizontal chain defines an interlacing grid. -/
theorem toPath_surj (hl : lam.length ≤ n) {d : Fin n → ℤ} (hd : ∀ i, 0 ≤ d i) :
    Function.Surjective (toPath (μ := μ) (lam := lam) (d := d)) := by
  intro b
  let f := fun j : ℕ => b.val ⟨min j n, by omega⟩
  have ff (j : ℕ) (hj : n ≤ j) : f j = lam := by
    simp only [f, min_eq_right hj]
    exact b.prop.2.2
  have hs (j : Fin n) : (f (j.val+1)).size = (f j).size + (d j).toNat ∧
      f j ≤ f (j.val+1) ∧ ∀ p, (f (j.val+1)).rowLen (p+1) ≤ (f j).rowLen p := by
    have hb := b.prop.2.1 j
    rw [hStrips, mem_filter, PairForm.mem_partitionsOf] at hb
    simp only [f, min_eq_left j.isLt.le, min_eq_left (show j.val+1 ≤ n from j.isLt)]
    exact hb
  let B : Grid := fun p j => (f j).rowLen p
  have fit : Fits μ lam n B := by
    unfold B
    constructor
    · constructor
      · intro p j
        by_cases hj : j < n
        · exact_mod_cast row_mono (hs ⟨j,hj⟩).2.1 p
        · rw [ff j (by omega), ff (j+1) (by omega)]
      · intro p j
        by_cases hj : j < n
        · exact_mod_cast (hs ⟨j,hj⟩).2.2 p
        · rw [ff j (by omega), ff (j+1) (by omega)]
          exact_mod_cast lam.rowLen_anti p (p+1) (by omega)
    · intro p
      rw [show f 0 = μ from b.prop.1]
    · intro p j hj
      rw [ff j hj]
    · intro p j hp
      have hb : f j ≤ lam := (b.bounds _).2
      have hh := row_mono hb p
      rw [rowLen_eq_zero_of_length_le (hl.trans hp)] at hh
      omega
  have shape (j : ℕ) : fit.shape j = f j := rows_eq (fun p => fit.rows j p)
  have hm (j : Fin n) : mass B j n = d j := by
    rw [fit.total, shape, shape, (hs j).1, Nat.cast_add, Int.toNat_of_nonneg (hd j)]
    omega
  refine ⟨⟨B,fit,hm⟩,Subtype.ext ?_⟩
  funext j
  change fit.shape j = b.val j
  rw [shape]
  unfold f
  simp [min_eq_left (show j.val ≤ n by omega)]

/-- Counting all flags over a signed determinant word, with empty
negative fibres as in the geometric formula. -/
theorem chains_eq_card (μ lam : YoungDiagram) (hl : lam.length ≤ n) (d : Fin n → ℤ) :
    chains (List.ofFn d) μ lam = (Nat.card (Fibre μ lam d) : ℚ) := by
  by_cases hd : ∀ j, 0 ≤ d j
  · rw [Nat.card_congr (Equiv.ofBijective _ ⟨toPath_inj,toPath_surj hl hd⟩), ← chains_card_path]
    simp [Int.toNat_of_nonneg (hd _)]
  · have : IsEmpty (Fibre μ lam d) := ⟨fun a => hd (nonneg a)⟩
    obtain ⟨i,hi⟩ := not_forall.mp hd
    have hz : word (List.ofFn d) = 0 := by
      rw [word, List.map_ofFn, List.prod_ofFn]
      apply prod_eq_zero (mem_univ i)
      simp [Function.comp_apply, hInt, lt_of_not_ge hi]
    rw [chains_eq, hz, mul_zero, SchurFacts.hallForm_zero_left]
    simp

/-- For nonnegative dimensions this is the geometric identification of the
grid fibre with the coordinate flags in the skew module. -/
def fixedEquiv (h : μ ≤ lam) (hl : lam.length ≤ n) (d : Fin n → ℤ) (hd : ∀ i, 0 ≤ d i) :
    Fibre μ lam d ≃ MacdonaldFlow.SkewFlag.FixedFlag μ lam (fun i => (d i.rev).toNat) 0 :=
  (Equiv.ofBijective _ ⟨toPath_inj,toPath_surj hl hd⟩).trans
    ((pathEquiv _).trans (MacdonaldFlow.SkewFlag.pieriEquivFixedFlag h _ 0))

/-- Grid cardinalities are the fixed-point counts, also for empty fibres. -/
theorem flagCount_card (h : μ ≤ lam) (hl : lam.length ≤ n) (d : Fin n → ℤ) :
    flagCount μ lam d = (Nat.card (Fibre μ lam d) : ℚ) := by
  unfold flagCount
  split_ifs with hd
  · rw [Nat.card_congr (fixedEquiv h hl d hd)]
  · have : IsEmpty (Fibre μ lam d) := ⟨fun a => hd (nonneg a)⟩
    simp

end UnionCorr.Horizontal.Ballot
