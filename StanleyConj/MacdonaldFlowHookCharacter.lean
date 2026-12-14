import StanleyConj.MacdonaldFlowCharacter

/-!
# The hook character of a skew diagram

We sum the pair calculation in `879bab1:notes/macdonald_flow_tangent_cone.md`,
§4, (9)–(11). The indices of the double sums are the growing columns,
in increasing order. The inner sums use physical rows, counted from zero.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun Geo

namespace MacdonaldFlow.Cone.Character

variable {G : Type*} [AddCommGroup G] {ν lam : YoungDiagram}

/-- Sum over the growing columns using their order-preserving labels. -/
theorem sum_columns {A : Type*} [AddCommMonoid A] (ν lam : YoungDiagram) (f : ℕ → A) :
    ∑ i, f (column ν lam i) = ∑ j ∈ colsOf (skew ν lam), f j := by
  refine sum_bij (fun i _ => column ν lam i)
    (fun i _ => orderEmbOfFin_mem _ rfl i)
    (fun _ _ _ _ he => (column ν lam).injective he) ?_ (fun _ _ => rfl)
  intro j hj
  obtain ⟨i, hi⟩ := exists_column (mem_colsOf_skew.mp hj)
  exact ⟨i, mem_univ _, hi⟩

/-- Sum over all skew cells by actual column heights, omitting every
unchanged column. -/
theorem skew_columns {A : Type*} [AddCommMonoid A] (ν lam : YoungDiagram)
    (f : ℕ × ℕ → A) :
    ∑ c ∈ skew ν lam, f c =
      ∑ i, ∑ r ∈ Ico (ν.colLen (column ν lam i)) (lam.colLen (column ν lam i)),
        f (r, column ν lam i) := by
  rw [sum_columns ν lam (fun j => ∑ r ∈ Ico (ν.colLen j) (lam.colLen j), f (r,j))]
  apply sum_finset_product_right
  rintro ⟨r,j⟩
  simp only [mem_colsOf_skew, mem_skew_col, mem_Ico]
  omega

/-- The sum of the added heights counts all skew cells once. -/
theorem sum_height (h : ν ≤ lam) :
    ∑ i, height ν lam i = lam.size - ν.size := by
  have hs := skew_columns ν lam (fun _ => (1 : ℕ))
  have hsub : ν.cells ⊆ lam.cells := h
  simpa [skew, card_sdiff_of_subset hsub, YoungDiagram.size, height] using hs.symm

/-- Contribution of one cell to the increment of the hook sum in column i. -/
def increment (i : ℕ) (g : ℤ → ℕ → G) (c : ℕ × ℕ) : G :=
  if i = c.2 then g 0 c.1 else if i < c.2 then
    g ((c.2 : ℤ) - i) c.1 - g ((c.2 : ℤ) - i - 1) c.1 else 0

/-- Summing the successive arm increments in a row gives the term for
column i if this row reaches i. -/
private theorem row_increment (i r n : ℕ) (g : ℤ → ℕ → G) :
    (∑ j ∈ range n, increment i g (r,j)) =
      if i < n then g (↑(n - (i+1))) r else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [increment]
    rcases lt_trichotomy i n with h | h | h
    · rw [ite_eq_left h, ite_eq_right h.ne, ite_eq_left h, ite_eq_left (by omega : i < n+1),
        show (↑(n - (i+1)) : ℤ) = n - (i : ℤ) - 1 by omega,
        show (↑(n+1 - (i+1)) : ℤ) = n - (i : ℤ) by omega]
      abel
    · simp [h]
    · simp [h.ne', h.not_gt, show ¬ i < n+1 by omega]

/-- The increments on the entire diagram reconstruct the hook sum
on the selected column. -/
theorem column_increment (ρ : YoungDiagram) (i : ℕ) (g : ℤ → ℕ → G) :
    ∑ c ∈ ρ.cells, increment i g c =
      ∑ c ∈ ρ.cells, if i = c.2 then g (ρ.arm c) c.1 else 0 := by
  rw [Windowing.sum_cells ρ _ le_rfl, Windowing.sum_cells ρ _ le_rfl]
  refine sum_congr rfl fun r _ => ?_
  rw [row_increment]
  simp [sum_ite_eq, YoungDiagram.arm, Nat.sub_sub]

variable (F : ℤ → ℤ → G)

/-- The part of the hook difference contributed by the growing columns
of one diagram, with the two boundary heights fixed. -/
def hookChange (ν lam ρ : YoungDiagram) : G :=
  ∑ c ∈ ρ.cells, if c.2 ∈ colsOf (skew ν lam) then
    hook F (ν.colLen c.2) (lam.colLen c.2) (ρ.arm c) c.1 else 0

/-- Each growing column accounts for the whole change of its hook
terms by incrementing the arms one cell at a time. -/
theorem hookChange_eq (ν lam ρ : YoungDiagram) :
    hookChange F ν lam ρ =
      ∑ i, ∑ c ∈ ρ.cells, increment (column ν lam i)
        (hook F (ν.colLen (column ν lam i)) (lam.colLen (column ν lam i))) c := by
  rw [sum_columns ν lam (fun j => ∑ c ∈ ρ.cells,
    increment j (hook F (ν.colLen j) (lam.colLen j)) c)]
  simp_rw [column_increment]
  rw [sum_comm]
  unfold hookChange
  refine sum_congr rfl fun c _ => ?_
  rw [sum_ite_eq']

/-- For a contained skew diagram the hook difference is a double sum
over the nonempty column chains. -/
theorem hookChange_sub (h : ν ≤ lam) :
    hookChange F ν lam lam - hookChange F ν lam ν =
    ∑ i, ∑ j, ∑ r ∈ Ico (ν.colLen (column ν lam j)) (lam.colLen (column ν lam j)),
      increment (column ν lam i) (hook F (ν.colLen (column ν lam i))
        (lam.colLen (column ν lam i))) (r, column ν lam j) := by
  rw [hookChange_eq, hookChange_eq, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sdiff_eq_sub (show ν.cells ⊆ lam.cells from h)]
  exact skew_columns ν lam _

/-- Interaction character at the two boundaries of the skew shape. -/
def interactionChange (ν lam : YoungDiagram) (i j : ℕ) : G :=
  interaction F ((j : ℤ) - i) (lam.colLen i - lam.colLen j) -
    interaction F ((j : ℤ) - i) (ν.colLen i - ν.colLen j)

/-- The term R minus its dual for a pair of physical columns. -/
def antisymmetric (ν lam : YoungDiagram) (i j : ℕ) : G :=
  remainder F (ν.colLen i) (lam.colLen i) (ν.colLen j) (lam.colLen j) ((j : ℤ)-i) -
    remainder (dual F) (ν.colLen i) (lam.colLen i) (ν.colLen j) (lam.colLen j) ((j : ℤ)-i)

/-- The hook increment and the endomorphism correction for the ordered
pair of columns i,j. Summing the two orientations gives (11). -/
def contribution (ν lam : YoungDiagram) (i j : ℕ) : G :=
  (∑ r ∈ Ico (ν.colLen j) (lam.colLen j),
    increment i (hook F (ν.colLen i) (lam.colLen i)) (r,j)) +
    remainder F (ν.colLen i) (lam.colLen i) (ν.colLen j) (lam.colLen j) ((j : ℤ)-i)

/-- The diagonal contributes no residual term, even for a tall column. -/
theorem contribution_self (h : ν ≤ lam) (i : ℕ) : contribution F ν lam i i = 0 := by
  simpa [contribution, increment] using diagonal F (colLen_mono h i)

/-- The two orientations of a pair contribute the interaction and the
antisymmetric term, without any height-order assumption on the increments. -/
theorem contribution_pair (h : ν ≤ lam) {i j : ℕ} (hij : i < j) :
    contribution F ν lam i j + contribution F ν lam j i =
      interactionChange F ν lam i j + antisymmetric F ν lam i j := by
  simp only [contribution, increment, ite_eq_right hij.ne, ite_eq_right hij.ne',
    ite_eq_left hij, ite_eq_right hij.not_gt, sum_const_zero, zero_add,
    add_assoc, interactionChange, antisymmetric, ← neg_sub (j : ℤ) (i : ℤ)]
  exact pair F (colLen_mono h i) (colLen_mono h j)
    (ν.colLen_anti _ _ hij.le) (lam.colLen_anti _ _ hij.le) _

/-- The full column terms before subtracting the direct levels. -/
def fullSum (ν lam : YoungDiagram) : G :=
  ∑ i, ∑ j, full F (ν.colLen (column ν lam i)) (ν.colLen (column ν lam j))
    (lam.colLen (column ν lam j)) ((column ν lam j : ℤ) - column ν lam i)

/-- Sum over the ordered pairs of skew cells for the two twists of End. -/
def endChange (ν lam : YoungDiagram) : G :=
  ∑ a ∈ skew ν lam, ∑ b ∈ skew ν lam,
    (F (1 - ((b.2 : ℤ)-a.2)) ((a.1 : ℤ)-b.1) -
     F (1 - ((b.2 : ℤ)-a.2)) ((a.1 : ℤ)-b.1 + 1))

/-- The full column terms minus the twisted endomorphism difference
reduce to chain endpoints by telescoping. -/
theorem fullSum_sub_endChange (h : ν ≤ lam) :
    fullSum F ν lam - endChange F ν lam =
      ∑ i, ∑ j, remainder F (ν.colLen (column ν lam i)) (lam.colLen (column ν lam i))
        (ν.colLen (column ν lam j)) (lam.colLen (column ν lam j))
        ((column ν lam j : ℤ) - column ν lam i) := by
  unfold fullSum endChange
  rw [skew_columns, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [skew_columns ν lam]
  rw [sum_comm (s := Ico _ _), ← sum_sub_distrib]
  exact sum_congr rfl fun j _ =>
    full_sub_twistedEnd F (colLen_mono h _) (colLen_mono h _) _

/-- The virtual character calculation of §4, equations (9)–(11), with
the mixed terms still in their inverted convention. The common direct
levels have cancelled before any torus specialization. -/
theorem character_identity (h : ν ≤ lam) :
    hookChange F ν lam lam - hookChange F ν lam ν +
      (fullSum F ν lam - endChange F ν lam) =
    ∑ i, ∑ j with i < j,
      (interactionChange F ν lam (column ν lam i) (column ν lam j) +
        antisymmetric F ν lam (column ν lam i) (column ν lam j)) := by
  rw [hookChange_sub F h, fullSum_sub_endChange F h]
  simp only [← sum_add_distrib]
  change (∑ i, ∑ j, contribution F ν lam (column ν lam i) (column ν lam j)) = _
  rw [split_pairs]
  simp only [contribution_self F h, sum_const_zero, zero_add]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  exact contribution_pair F h ((column ν lam).strictMono (mem_filter.mp hj).2)
end MacdonaldFlow.Cone.Character
