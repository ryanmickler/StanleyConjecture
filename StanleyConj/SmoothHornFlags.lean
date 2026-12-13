import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# The two block decompositions of the flag equations

This gives a linear algebra formulation of the two-block argument in §2 of
`notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026). A pattern specifies the entries
of a matrix required to vanish in each of three pairs of bases. A row split
and a column split can be tested separately. If the two pairs of flags can
be recombined, the equations must also determine each individual block.
-/

noncomputable section

open Matrix

namespace UnionCorr.StanleySmooth.Horn.Flags

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

set_option backward.isDefEq.respectTransparency false in
/-- The two input flags and the flag for the complementary output diagram. -/
inductive Side
  | left
  | right
  | out
  deriving Fintype, DecidableEq

/-- The entries of a matrix to be tested in each pair of ordered bases. -/
abbrev Pattern (ι κ : Type) := Side → ι → κ → Prop

/-- Three lists of vectors. Their rows represent flag bases when each
matrix is nonsingular. -/
abbrev Frames (ι : Type) := Side → Matrix ι ι ℂ

/-- Every list in the triple is a basis. -/
def Bases (A : Frames ι) : Prop := ∀ s, (A s).det ≠ 0

/-- A matrix in the chosen pairs of bases. Its entries pair the vectors
in the two corresponding lists. -/
def entries (A : Frames ι) (B : Frames κ) (M : Matrix ι κ ℂ) (s : Side) : Matrix ι κ ℂ :=
  A s * M * (B s)ᵀ

/-- The only map satisfying the homogeneous flag incidence conditions
is zero. This is the transverse case of the Schubert tangent-space test. -/
def Transverse (T : Pattern ι κ) (A : Frames ι) (B : Frames κ) : Prop :=
  ∀ M : Matrix ι κ ℂ, (∀ s i j, T s i j → entries A B M s i j = 0) → M = 0

/-- The first triple of flags from one transverse pair can be used with
the second triple of another transverse pair. -/
def Recombines (T : Pattern ι κ) : Prop :=
  ∀ (A A' : Frames ι) (B B' : Frames κ), Bases A → Bases A' → Bases B → Bases B' →
    Transverse T A B → Transverse T A' B' → Transverse T A B'

/-- Transposition switches the two sets of indices of a flag condition. -/
def swap (T : Pattern ι κ) : Pattern κ ι := fun s j i => T s i j

omit [DecidableEq ι] [DecidableEq κ] in
/-- Transposition exchanges the factors of the matrix pairing. -/
theorem entries_transpose (A : Frames ι) (B : Frames κ) (M : Matrix ι κ ℂ) (s : Side) :
    entries B A Mᵀ s = (entries A B M s)ᵀ := by
  simp [entries, Matrix.transpose_mul, Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The transverse condition is unchanged by transposing all the data. -/
theorem transverse_swap {T : Pattern ι κ} {A : Frames ι} {B : Frames κ}
    (h : Transverse T A B) : Transverse (swap T) B A := by
  intro M hM
  apply Matrix.transpose_injective
  rw [transpose_zero]
  apply h
  intro s i j hij
  rw [entries_transpose, transpose_apply]
  exact hM s j i hij

/-- The two given patterns are obtained by disjointly splitting the rows
on each side, using a separate permutation of the labels on each side. -/
def RowSplit (T : Pattern (ι ⊕ ι) κ) (U V : Pattern ι κ)
    (e : Side → Equiv.Perm (ι ⊕ ι)) : Prop :=
  (∀ s i j, T s (e s (.inl i)) j ↔ U s i j) ∧
  (∀ s i j, T s (e s (.inr i)) j ↔ V s i j)

/-- Interleave the two block bases in the prescribed order on each side. -/
def join (e : Side → Equiv.Perm (ι ⊕ ι)) (A C : Frames ι) : Frames (ι ⊕ ι) :=
  fun s => (fromBlocks (A s) 0 0 (C s)).submatrix (e s).symm id

/-- A permutation of the union of two block bases is still a basis. -/
theorem join_bases (e : Side → Equiv.Perm (ι ⊕ ι)) {A C : Frames ι}
    (hA : Bases A) (hC : Bases C) : Bases (join e A C) := by
  intro s
  rw [join, det_permute, det_fromBlocks_zero₂₁]
  exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) (mul_ne_zero (hA s) (hC s))

omit [DecidableEq ι] [DecidableEq κ] in
/-- The evaluation on the first block uses only the top rows of the map. -/
theorem entries_join_left (e : Side → Equiv.Perm (ι ⊕ ι)) (A C : Frames ι) (B : Frames κ)
    (M : Matrix (ι ⊕ ι) κ ℂ) (s : Side) (i : ι) (j : κ) :
    entries (join e A C) B M s (e s (.inl i)) j =
      entries A B (M.submatrix Sum.inl id) s i j := by
  simp [entries, join, Matrix.mul_apply, Fintype.sum_sum_type]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The evaluation on the second block uses only the bottom rows of the map. -/
theorem entries_join_right (e : Side → Equiv.Perm (ι ⊕ ι)) (A C : Frames ι) (B : Frames κ)
    (M : Matrix (ι ⊕ ι) κ ℂ) (s : Side) (i : ι) (j : κ) :
    entries (join e A C) B M s (e s (.inr i)) j =
      entries C B (M.submatrix Sum.inr id) s i j := by
  simp [entries, join, Matrix.mul_apply, Fintype.sum_sum_type]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Two transverse pairs with a common column basis triple give a transverse
pair on their union, by restricting the kernel equations to the two blocks. -/
theorem transverse_join {T : Pattern (ι ⊕ ι) κ} {U V : Pattern ι κ}
    {e : Side → Equiv.Perm (ι ⊕ ι)} (hs : RowSplit T U V e)
    {A C : Frames ι} {B : Frames κ} (hu : Transverse U A B) (hv : Transverse V C B) :
    Transverse T (join e A C) B := by
  intro M hM
  have hl : M.submatrix Sum.inl id = 0 := by
    apply hu
    intro s i j hij
    rw [← entries_join_left e A C]
    exact hM _ _ _ ((hs.1 s i j).mpr hij)
  have hr : M.submatrix Sum.inr id = 0 := by
    apply hv
    intro s i j hij
    rw [← entries_join_right e A C]
    exact hM _ _ _ ((hs.2 s i j).mpr hij)
  ext i j
  cases i with
  | inl i => exact congrFun (congrFun hl i) j
  | inr i => exact congrFun (congrFun hr i) j

/-- Restrict the equations to the first row block and second column
block. The two assignments of labels to blocks may differ by side. -/
def mixed (T : Pattern (ι ⊕ ι) (κ ⊕ κ))
    (e : Side → Equiv.Perm (ι ⊕ ι)) (f : Side → Equiv.Perm (κ ⊕ κ)) :
    Pattern ι κ := fun s i j => T s (e s (.inl i)) (f s (.inr j))

omit [DecidableEq ι] [DecidableEq κ] in
/-- For a map supported in the upper right block, the entries in the
two joined bases are supported in the corresponding permuted block. -/
theorem entries_mixed (e : Side → Equiv.Perm (ι ⊕ ι)) (f : Side → Equiv.Perm (κ ⊕ κ))
    (A C : Frames ι) (B D : Frames κ) (M : Matrix ι κ ℂ) (s : Side)
    (i : ι ⊕ ι) (j : κ ⊕ κ) :
    entries (join e A C) (join f B D) (fromBlocks 0 M 0 0) s (e s i) (f s j) =
      fromBlocks 0 (entries A D M s) 0 0 i j := by
  cases i <;> cases j <;>
    simp [entries, join, Matrix.mul_apply, Fintype.sum_sum_type]

omit [DecidableEq ι] [DecidableEq κ] in
/-- For transverse joined bases the equations must have zero kernel
already on the upper right block. -/
theorem transverse_mixed {T : Pattern (ι ⊕ ι) (κ ⊕ κ)}
    {e : Side → Equiv.Perm (ι ⊕ ι)} {f : Side → Equiv.Perm (κ ⊕ κ)}
    {A C : Frames ι} {B D : Frames κ}
    (h : Transverse T (join e A C) (join f B D)) :
    Transverse (mixed T e f) A D := by
  intro M hM
  have he : (fromBlocks 0 M 0 0 : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) = 0 := by
    apply h
    intro s i j
    obtain ⟨u, rfl⟩ := (e s).surjective i
    obtain ⟨v, rfl⟩ := (f s).surjective j
    rw [entries_mixed]
    rcases u with u | u <;> rcases v with v | v
    · exact fun _ => rfl
    · exact fun ht => hM s u v ht
    · exact fun _ => rfl
    · exact fun _ => rfl
  ext i j
  exact congrFun (congrFun he (.inl i)) (.inr j)

/-- A transverse pair with genuine bases. -/
def Realized (T : Pattern ι κ) : Prop :=
  ∃ A B, Bases A ∧ Bases B ∧ Transverse T A B

/-- With common complementary bases for each split, recombination forces
the mixed pattern to have a transverse realization. -/
theorem mixed_of_splits {T : Pattern (ι ⊕ ι) (κ ⊕ κ)}
    {e : Side → Equiv.Perm (ι ⊕ ι)} {f : Side → Equiv.Perm (κ ⊕ κ)}
    {U V : Pattern ι (κ ⊕ κ)} {W Z : Pattern κ (ι ⊕ ι)}
    (ht : Recombines T) (hr : RowSplit T U V e) (hc : RowSplit (swap T) W Z f)
    (h₁ : ∃ A C B, Bases A ∧ Bases C ∧ Bases B ∧ Transverse U A B ∧ Transverse V C B)
    (h₂ : ∃ B D A, Bases B ∧ Bases D ∧ Bases A ∧ Transverse W B A ∧ Transverse Z D A) :
    Realized (mixed T e f) := by
  obtain ⟨A, C, H, ha, hc', hh, hu, hv⟩ := h₁
  obtain ⟨B, D, L, hb, hd, hl, hw, hz⟩ := h₂
  exact ⟨A, D, ha, hd, transverse_mixed (ht _ _ _ _ (join_bases e ha hc') hl
    hh (join_bases f hb hd) (transverse_join hr hu hv)
    (transverse_swap (transverse_join hc hw hz)))⟩

end UnionCorr.StanleySmooth.Horn.Flags
