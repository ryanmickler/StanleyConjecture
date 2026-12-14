import StanleyConj.MacdonaldFlowCharacter

/-!
# The character identity over all growing columns

This module sums the identities for one column and for one pair of columns
from `MacdonaldFlowCharacter` over all growing columns of λ/ν. The result,
`MacdonaldFlow.Cone.Character.character_identity`, is the identity of
virtual characters behind (11) in
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4: for
ν ⊆ λ,

  (ℬ − M°) + (T_0 − T_0/β − q(1 − u)D) = Σ_{i < j} (𝒜_{ij} + R_ij − R_ij^*),

where the left side is restricted to the growing columns as in the note,
𝒜_{ij} is the term of the interaction character 𝒜 for the pair i < j of
growing columns, and R_ij is the remainder of the pair. It is the additive
step of the endpoint identity (8) of that note.

As in `MacdonaldFlowCharacter`, a virtual character is recorded through an
arbitrary function F : ℤ → ℤ → G into an additive commutative group, and
the identity holds for every F before any specialization of q and u. The
hook terms are summed by telescoping in the arm: the contribution of a
cell with arm a in column i is the sum of the changes caused by the cells
to its right (`MacdonaldFlow.Cone.Character.column_increment`).

## Notation

Diagrams are in French notation, with rows and columns counted from zero.
The growing columns, the columns of λ that contain a cell of λ/ν, are
indexed by their rank in increasing order, and b_i (`column ν lam i`) is
the column index of the i-th one. For a column b, V_b and L_b are its
lengths in ν and in λ. Further q and u := t⁻¹ are the plane characters,
β := qu, and a cell (r, c) has weight wt(r, c) := q^c u^r. The image F(χ)
of a virtual character χ, the objects ℬ, M°, 𝒜, T_0, D and R_ij, the hook
term η_{v,l}(a, r) := (u^{−l} − βu^{−v}) q^a u^r and the interaction term
𝒜_d(n) := (β − 1) q^d Σ_{1 ≤ r ≤ n} u^{−r} are those of
`MacdonaldFlowCharacter` and of §4 of the note.

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4,
paragraph "Comparing (9) and (10)" and (11);
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
"Proof of the endpoint identity".
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun Geo

namespace MacdonaldFlow.Cone.Character

variable {G : Type*} [AddCommGroup G] {ν lam : YoungDiagram}

/-- The sum of f(b_i) over the ranks i of the growing columns equals the sum of
f over the set of growing columns. -/
theorem sum_columns {A : Type*} [AddCommMonoid A] (ν lam : YoungDiagram) (f : ℕ → A) :
    ∑ i, f (column ν lam i) = ∑ j ∈ colsOf (skew ν lam), f j := by
  refine sum_bij (fun i _ => column ν lam i)
    (fun i _ => orderEmbOfFin_mem _ rfl i)
    (fun _ _ _ _ he => (column ν lam).injective he) ?_ (fun _ _ => rfl)
  intro j hj
  obtain ⟨i, hi⟩ := exists_column (mem_colsOf_skew.mp hj)
  exact ⟨i, mem_univ _, hi⟩

/-- The sum of f over the cells of λ/ν equals the sum over the growing columns
b of the sum of f(r, b) over the rows V_b ≤ r < L_b. -/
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

/-- For ν ⊆ λ, the added heights of the growing columns sum to |λ| − |ν|. -/
theorem sum_height (h : ν ≤ lam) :
    ∑ i, height ν lam i = lam.size - ν.size := by
  have hs := skew_columns ν lam (fun _ => (1 : ℕ))
  have hsub : ν.cells ⊆ lam.cells := h
  simpa [skew, card_sdiff_of_subset hsub, YoungDiagram.size, height] using hs.symm

/-- The contribution of a cell c = (r, b) to the hook term of column i, for a
function g of the arm and the row: g(0, r) if b = i,
g(b − i, r) − g(b − i − 1, r) if b > i, and 0 if b < i. -/
def increment (i : ℕ) (g : ℤ → ℕ → G) (c : ℕ × ℕ) : G :=
  if i = c.2 then g 0 c.1 else if i < c.2 then
    g ((c.2 : ℤ) - i) c.1 - g ((c.2 : ℤ) - i - 1) c.1 else 0

/-- In row r of length n, the sum over the cells of their increments for
column i (`increment i g`) is g(n − i − 1, r) if i < n and 0 otherwise, the
term of the cell in column i with arm n − i − 1. -/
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

/-- For a diagram ρ, the sum over the cells of ρ of their increments for
column i (`increment i g`) equals the sum of g(a_ρ(c), r) over the cells
c = (r, i) of ρ in column i, where a_ρ(c) is the arm of c in ρ. -/
theorem column_increment (ρ : YoungDiagram) (i : ℕ) (g : ℤ → ℕ → G) :
    ∑ c ∈ ρ.cells, increment i g c =
      ∑ c ∈ ρ.cells, if i = c.2 then g (ρ.arm c) c.1 else 0 := by
  rw [Windowing.sum_cells ρ _ le_rfl, Windowing.sum_cells ρ _ le_rfl]
  refine sum_congr rfl fun r _ => ?_
  rw [row_increment]
  simp [sum_ite_eq, YoungDiagram.arm, Nat.sub_sub]

variable (F : ℤ → ℤ → G)

/-- The hook terms of a diagram ρ in the growing columns of λ/ν: the sum, over
the cells c = (r, b) of ρ with b a growing column, of
F(η_{V_b,L_b}(a_ρ(c), r)). The difference of its values at ρ = λ and
ρ = ν is the image under F of ℬ − M° restricted to the growing columns. -/
def hookChange (ν lam ρ : YoungDiagram) : G :=
  ∑ c ∈ ρ.cells, if c.2 ∈ colsOf (skew ν lam) then
    hook F (ν.colLen c.2) (lam.colLen c.2) (ρ.arm c) c.1 else 0

/-- The hook terms of ρ (`hookChange`) equal the sum, over the growing columns
b and the cells c of ρ, of the increment at c for column b of the function
(a, r) ↦ F(η_{V_b,L_b}(a, r)) (`increment`). -/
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

/-- For ν ⊆ λ, the difference of the hook terms of λ and of ν is the sum, over
pairs of growing columns b and b′ and the rows r of the cells of λ/ν in
column b′, of the increment at (r, b′) for column b of the function
(a, r) ↦ F(η_{V_b,L_b}(a, r)). -/
theorem hookChange_sub (h : ν ≤ lam) :
    hookChange F ν lam lam - hookChange F ν lam ν =
    ∑ i, ∑ j, ∑ r ∈ Ico (ν.colLen (column ν lam j)) (lam.colLen (column ν lam j)),
      increment (column ν lam i) (hook F (ν.colLen (column ν lam i))
        (lam.colLen (column ν lam i))) (r, column ν lam j) := by
  rw [hookChange_eq, hookChange_eq, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sdiff_eq_sub (show ν.cells ⊆ lam.cells from h)]
  exact skew_columns ν lam _

/-- The image under F of the term 𝒜_{ij} := 𝒜_{j−i}(L_i − L_j) − 𝒜_{j−i}(V_i − V_j)
of the interaction character for columns i and j, with truncated
subtraction of the lengths. -/
def interactionChange (ν lam : YoungDiagram) (i j : ℕ) : G :=
  interaction F ((j : ℤ) - i) (lam.colLen i - lam.colLen j) -
    interaction F ((j : ℤ) - i) (ν.colLen i - ν.colLen j)

/-- The image under F of R_ij − R_ij^* for columns i and j, where R_ij is the
remainder (`remainder`) for the lengths of columns i and j and d = j − i. -/
def antisymmetric (ν lam : YoungDiagram) (i j : ℕ) : G :=
  remainder F (ν.colLen i) (lam.colLen i) (ν.colLen j) (lam.colLen j) ((j : ℤ)-i) -
    remainder (dual F) (ν.colLen i) (lam.colLen i) (ν.colLen j) (lam.colLen j) ((j : ℤ)-i)

/-- The contribution of the ordered pair of columns (i, j): the increments of
the hook terms of column i at the cells of λ/ν in column j, plus R_ij. -/
def contribution (ν lam : YoungDiagram) (i j : ℕ) : G :=
  (∑ r ∈ Ico (ν.colLen j) (lam.colLen j),
    increment i (hook F (ν.colLen i) (lam.colLen i)) (r,j)) +
    remainder F (ν.colLen i) (lam.colLen i) (ν.colLen j) (lam.colLen j) ((j : ℤ)-i)

/-- For ν ⊆ λ and every column i, the contribution of the pair (i, i) is zero,
by `diagonal`. -/
theorem contribution_self (h : ν ≤ lam) (i : ℕ) : contribution F ν lam i i = 0 := by
  simpa [contribution, increment] using diagonal F (colLen_mono h i)

/-- For ν ⊆ λ and columns i < j, the contributions of (i, j) and (j, i) sum to
the image under F of 𝒜_{ij} + R_ij − R_ij^*, by `pair`. No
inequality between the added heights of the two columns is assumed. -/
theorem contribution_pair (h : ν ≤ lam) {i j : ℕ} (hij : i < j) :
    contribution F ν lam i j + contribution F ν lam j i =
      interactionChange F ν lam i j + antisymmetric F ν lam i j := by
  simp only [contribution, increment, ite_eq_right hij.ne, ite_eq_right hij.ne',
    ite_eq_left hij, ite_eq_right hij.not_gt, sum_const_zero, zero_add,
    add_assoc, interactionChange, antisymmetric, ← neg_sub (j : ℤ) (i : ℤ)]
  exact pair F (colLen_mono h i) (colLen_mono h j)
    (ν.colLen_anti _ _ hij.le) (lam.colLen_anti _ _ hij.le) _

/-- The image under F of T_0 − T_0/β: the sum of the images of
(T_0 − T_0/β)_{ij} over all ordered pairs of growing columns (i, j), with
sink column i and source column j. -/
def fullSum (ν lam : YoungDiagram) : G :=
  ∑ i, ∑ j, full F (ν.colLen (column ν lam i)) (ν.colLen (column ν lam j))
    (lam.colLen (column ν lam j)) ((column ν lam j : ℤ) - column ν lam i)

/-- The image under F of qD − βD: the sum, over the ordered pairs (a, b) of
cells of λ/ν, of the images of q · wt(a)/wt(b) and of −β · wt(a)/wt(b). -/
def endChange (ν lam : YoungDiagram) : G :=
  ∑ a ∈ skew ν lam, ∑ b ∈ skew ν lam,
    (F (1 - ((b.2 : ℤ)-a.2)) ((a.1 : ℤ)-b.1) -
     F (1 - ((b.2 : ℤ)-a.2)) ((a.1 : ℤ)-b.1 + 1))

/-- For ν ⊆ λ, the image under F of (T_0 − T_0/β) − (qD − βD) is the sum of the
images of R_ij over all ordered pairs of growing columns, by
`full_sub_twistedEnd`. -/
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

/-- The character identity behind (11) of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4. For ν ⊆ λ
and every F, the hook terms (ℬ − M°, with the second sum of M inverted)
plus the image of T_0 − T_0/β − q(1 − u)D equal the sum, over pairs i < j of
growing columns, of 𝒜_{ij} + R_ij − R_ij^*. The identity holds before any
specialization of q and u. It is the additive form of the comparison of
(9) and (10) used in the proof of the endpoint identity (8). -/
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
