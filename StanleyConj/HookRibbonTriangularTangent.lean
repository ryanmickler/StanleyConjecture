import StanleyConj.HookRibbonToursStack
import Mathlib.Algebra.Group.Basic

/-!
# Strict triangular shears at a matching

We use the matrix-unit argument of *The components of the circular
degeneration for hooks*, §2 (unpublished `bdd_circular_loops.md` at
`52e4bc7`). On the line oriented to the right, `v s t` denotes the
variation of the entry for the arrow from `s` to `t`. The coefficient of
the shear from `i` to `j` is `shear L v i j`. Both functions take the
source index first.

The tangent equations used here are the linearizations of the rank
bounds at full rank and the square-zero equation. Only the coordinates
off the matching are needed for the off-block specialization. This
allows us to use strictly triangular units throughout.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours.Matching

open Classical

variable {n : ℕ} {f : ℕ → Bool} {L : List (ℕ × ℕ)}
  {K : Type*} [AddCommGroup K] {v : ℕ → ℕ → K} {s d i j k t : ℕ}

/-- The three linear conditions on an array at a matching with all
matched entries equal to the same nonzero scalar. The second condition
is the vanishing of the block from the kernel to the cokernel, and the
third is the entry of the linearized square at a pair of matched ends. -/
structure TangentEquations (L : List (ℕ × ℕ)) (v : ℕ → ℕ → K) : Prop where
  triangular : ∀ s t, t ≤ s → v s t = 0
  rank : ∀ s t, (¬ ∃ d, (s,d) ∈ L) → (¬ ∃ k, (k,t) ∈ L) → v s t = 0
  square : ∀ s d k t, (s,d) ∈ L → (k,t) ∈ L → v s k + v d t = 0

/-- Distinct arcs cannot have the same source. -/
theorem same_start (h : Matching f n L) (hi : (s,i) ∈ L) (hj : (s,j) ∈ L) : i = j :=
  congrArg Prod.snd (List.inj_on_of_nodup_map h.starts hi hj rfl)

/-- Distinct arcs cannot have the same target. -/
theorem same_end (h : Matching f n L) (hi : (i,t) ∈ L) (hj : (j,t) ∈ L) : i = j :=
  congrArg Prod.fst (List.inj_on_of_nodup_map h.ends hi hj rfl)

/-- A target cannot be the start of a second arc. -/
theorem no_next (h : Matching f n L) (hs : (s,d) ∈ L) : ¬ ∃ k, (d,k) ∈ L := by
  rintro ⟨k,hk⟩
  have h₁ : f d = false := (h.arc _ hs).2.2.2.2
  have h₂ : f d = true := (h.arc _ hk).2.2.2.1
  simp [h₁] at h₂

/-- A source cannot be the target of a second arc. -/
theorem no_prev (h : Matching f n L) (hs : (s,d) ∈ L) : ¬ ∃ k, (k,s) ∈ L := by
  rintro ⟨k,hk⟩
  exact h.no_next hk ⟨_,hs⟩

/-- The entry assigned to the strict shear from `i` to `j`. When both
row and column operations can produce one entry, we use the row
operation. A shear with two effects is determined by its row operation. -/
def shear (L : List (ℕ × ℕ)) (v : ℕ → ℕ → K) (i j : ℕ) : K :=
  if i < j then
    if h : ∃ x, (x,i) ∈ L then v h.choose j
    else if g : ∃ y, (j,y) ∈ L then
      if ∃ z, (i,z) ∈ L ∧ z < g.choose then 0 else -v i g.choose
    else 0
  else 0

/-- There is no diagonal or backward shear. -/
theorem shear_zero (h : j ≤ i) : shear L v i j = 0 := by
  simp [shear, not_lt.mpr h]

/-- If `i` is matched as a target, the row operation prescribes the
coefficient. -/
theorem shear_row (h : Matching f n L) (hs : (s,i) ∈ L) (hij : i < j) :
    shear L v i j = v s j := by
  have he : ∃ x, (x,i) ∈ L := ⟨_,hs⟩
  unfold shear
  rw [ite_eq_left hij, dite_eq_left he, h.same_end he.choose_spec hs]

/-- If `i` has no incoming arc and `j` has an outgoing arc, use the
column operation exactly when no earlier row operation supplies it. -/
theorem shear_column (h : Matching f n L) (hi : ¬ ∃ x, (x,i) ∈ L) (hj : (j,t) ∈ L)
    (hij : i < j) :
    shear L v i j = if ∃ z, (i,z) ∈ L ∧ z < t then 0 else -v i t := by
  have he : ∃ y, (j,y) ∈ L := ⟨_,hj⟩
  unfold shear
  rw [ite_eq_left hij, dite_eq_right hi, dite_eq_left he, h.same_start he.choose_spec hj]

/-- A position inside an arc that is not a target starts an arc
ending strictly inside the original one. -/
theorem inner_start (h : Matching f n L) (hs : (s,d) ∈ L)
    (h₁ : s < t) (h₂ : t < d) (ht : ¬ ∃ k, (k,t) ∈ L) :
    ∃ j, (t,j) ∈ L ∧ j < d := by
  obtain ⟨⟨x,y⟩,he,eq⟩ := h.inside _ hs t h₁ h₂
  change x = t ∨ y = t at eq
  rcases eq with rfl | rfl
  · exact ⟨_,he,h.planar _ hs _ he h₁ h₂⟩
  · exact (ht ⟨_,he⟩).elim

/-- A position inside an arc that is not a source ends an arc
starting strictly inside the original one. -/
theorem inner_end (h : Matching f n L) (ht : (k,t) ∈ L)
    (h₁ : k < s) (h₂ : s < t) (hs : ¬ ∃ d, (s,d) ∈ L) :
    ∃ j, (j,s) ∈ L ∧ k < j := by
  obtain ⟨⟨x,y⟩,he,eq⟩ := h.inside _ ht s h₁ h₂
  change x = s ∨ y = s at eq
  rcases eq with rfl | rfl
  · exact (hs ⟨_,he⟩).elim
  · refine ⟨_,he,?_⟩
    rcases lt_trichotomy k x with hlt | rfl | hlt
    · exact hlt
    · exact (h₂.ne (h.same_start he ht)).elim
    · exact (h₂.not_ge (h.planar _ he _ ht hlt h₁).le).elim

/-- If only a row operation is available, an attempted backward
shear has zero coefficient by the square-zero linearization. -/
theorem shear_row_only (h : Matching f n L) (hv : TangentEquations L v)
    (hs : (s,d) ∈ L) (ht : ¬ ∃ k, (k,t) ∈ L) (hst : s < t) :
    shear L v d t = v s t := by
  rcases lt_trichotomy d t with hlt | rfl | hlt
  · exact h.shear_row hs hlt
  · exact (ht ⟨_,hs⟩).elim
  · obtain ⟨j,hj,hd⟩ := h.inner_start hs hst hlt ht
    have he := hv.square _ _ _ _ hs hj
    rw [hv.triangular _ _ hd.le,add_zero] at he
    rw [shear_zero hlt.le,he]

/-- If only a column operation is available, use the square-zero
linearization when the required shear also has a row term. -/
theorem shear_column_only (h : Matching f n L) (hv : TangentEquations L v)
    (hs : ¬ ∃ d, (s,d) ∈ L) (ht : (k,t) ∈ L) (hst : s < t) :
    shear L v s k = -v s t := by
  rcases lt_trichotomy s k with hlt | rfl | hlt
  · by_cases he : ∃ x, (x,s) ∈ L
    · obtain ⟨x,hx⟩ := he
      rw [h.shear_row hx hlt]
      exact eq_neg_of_add_eq_zero_left (hv.square _ _ _ _ hx ht)
    · rw [h.shear_column he ht hlt, ite_eq_right]
      rintro ⟨z,hz,_⟩
      exact hs ⟨z,hz⟩
  · exact (hs ⟨_,ht⟩).elim
  · obtain ⟨j,hj,hk⟩ := h.inner_end ht hlt hst hs
    have he := hv.square _ _ _ _ hj ht
    rw [hv.triangular _ _ hk.le,zero_add] at he
    rw [shear_zero hlt.le,he,neg_zero]

/-- When both operations can supply the entry, noncrossing rules
out the possibility that both would require backward shears. The
choice in `shear` counts the entry only once. -/
theorem shear_both (h : Matching f n L) (hs : (s,d) ∈ L) (ht : (k,t) ∈ L)
    (hst : s < t) (hne : (s,t) ∉ L) :
    shear L v d t - shear L v s k = v s t := by
  rcases lt_trichotomy d t with hlt | rfl | hlt
  · rw [h.shear_row hs hlt]
    by_cases hsk : s < k
    · rw [h.shear_column (h.no_prev hs) ht hsk, ite_eq_left ⟨d,hs,hlt⟩, sub_zero]
    · rw [shear_zero (le_of_not_gt hsk), sub_zero]
  · exact (hne hs).elim
  · have hsk : s < k := by
      rcases lt_trichotomy s k with hsk | rfl | hsk
      · exact hsk
      · exact (hne ht).elim
      · exact (hlt.not_ge (h.planar _ ht _ hs hsk hst).le).elim
    have hz : ¬ ∃ z, (s,z) ∈ L ∧ z < t := by
      rintro ⟨z,hz,ht'⟩
      exact hlt.not_ge ((h.same_start hs hz).trans_lt ht').le
    rw [shear_zero hlt.le, h.shear_column (h.no_prev hs) ht hsk, ite_eq_right hz,
      zero_sub,neg_neg]

/-- Row contribution of the commutator, read along the unique
matched arrow leaving `s` if there is one. -/
def rowTerm (L : List (ℕ × ℕ)) (E : ℕ → ℕ → K) (s t : ℕ) : K :=
  if hs : ∃ d, (s,d) ∈ L then E hs.choose t else 0

/-- Column contribution before the commutator sign, read along
the unique matched arrow entering `t` if there is one. -/
def columnTerm (L : List (ℕ × ℕ)) (E : ℕ → ℕ → K) (s t : ℕ) : K :=
  if ht : ∃ k, (k,t) ∈ L then E s ht.choose else 0

/-- **Strict triangular commutator formula.** Every off-matching
coordinate of a solution of the three tangent equations is given
by one common strictly triangular array of shear coefficients.
For a matching whose entries all equal a scalar other than one,
divide the array by that scalar. -/
theorem strict_commutator (h : Matching f n L) (hv : TangentEquations L v)
    (hst : s < t) (hne : (s,t) ∉ L) :
    rowTerm L (shear L v) s t - columnTerm L (shear L v) s t = v s t := by
  unfold rowTerm columnTerm
  by_cases hs : ∃ d, (s,d) ∈ L
  · rw [dite_eq_left hs]
    by_cases ht : ∃ k, (k,t) ∈ L
    · rw [dite_eq_left ht]
      exact h.shear_both hs.choose_spec ht.choose_spec hst hne
    · rw [dite_eq_right ht,sub_zero]
      exact h.shear_row_only hv hs.choose_spec ht hst
  · rw [dite_eq_right hs]
    by_cases ht : ∃ k, (k,t) ∈ L
    · rw [dite_eq_left ht,zero_sub,h.shear_column_only hv hs ht.choose_spec hst,neg_neg]
    · rw [dite_eq_right ht,sub_zero,hv.rank s t hs ht]

end SymFun.HookRibbon.Circular.Tours.Matching
