import StanleyConj.HiveFlatspaces
import StanleyConj.HivePuzzleDefs

/-!
# Signed increments on the triangular grid

We use §2 of `notes/inprogress/hive_library/incidence.md` at 7cf1bf54.
Index every edge by its unique upward triangle and its direction, in the
order vertical, diagonal, horizontal. Reverse the diagonal increment so
that the three increments sum to zero on each triangle.
-/

noncomputable section
open Finset TriGrid
open scoped Classical
namespace Hive.Grid

variable {n : ℕ} {p q : Vtx} {t d : Fin 3} {f : Vtx → ℚ}

/-- The upward triangle based at `p` lies in the grid. -/
def Up (n : ℕ) (p : Vtx) : Prop := 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < n

/-- The downward triangle based at `q` lies in the grid. -/
def Down (n : ℕ) (q : Vtx) : Prop := 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 < n

/-- The down triangle across side `d` of an up triangle. -/
def across (p : Vtx) (d : Fin 3) : Vtx := ![(p.1 - 1, p.2), p, (p.1, p.2 + 1)] d

/-- The up triangle across side `d` of a down triangle. -/
def adj (q : Vtx) (d : Fin 3) : Vtx := ![(q.1 + 1, q.2), q, (q.1, q.2 - 1)] d

/-- The base point of an edge in the orientation of `Hive.Puzzle`. -/
def base (p : Vtx) (d : Fin 3) : Vtx := ![p, p, (p.1, p.2 + 1)] d

/-- Crossing the same side twice returns to the up triangle. -/
@[simp] theorem adj_across (p : Vtx) (d : Fin 3) : adj (across p d) d = p := by
  fin_cases d <;> simp [adj, across]

/-- Crossing the same side twice returns to the down triangle. -/
@[simp] theorem across_adj (q : Vtx) (d : Fin 3) : across (adj q d) d = q := by
  fin_cases d <;> simp [adj, across]

/-- All sides of a down triangle are interior. -/
theorem Down.adj_up (hq : Down n q) (d : Fin 3) : Up n (adj q d) := by
  fin_cases d <;> simp [Down, Up, adj] at * <;> omega

/-- An interior edge is the short diagonal of a grid rhombus. -/
theorem interior_iff : RhombIn n (base p d) (dirZMod d) ↔ Up n p ∧ Down n (across p d) := by
  obtain ⟨j,i⟩ := p
  fin_cases d <;> simp [base, dirZMod, across, Up, Down, rhombIn_zero_iff,
    rhombIn_one_iff, rhombIn_two_iff] <;> omega

/-- Signed increments read around the up triangle, with the diagonal reversed. -/
def grad (g : Vtx → ℚ) (p : Vtx) (d : Fin 3) : ℚ :=
  ![g (p.1, p.2+1) - g p, g p - g (p.1+1, p.2+1),
    g (p.1+1, p.2+1) - g (p.1, p.2+1)] d

/-- The three increments of an up triangle sum to zero. -/
theorem grad_up (g : Vtx → ℚ) (p : Vtx) : ∑ d, grad g p d = 0 := by
  simp [Fin.sum_univ_three, grad]

/-- The three increments of a down triangle sum to zero. -/
theorem grad_down (g : Vtx → ℚ) (q : Vtx) : ∑ d, grad g (adj q d) d = 0 := by
  simp [Fin.sum_univ_three, grad, adj]

/-- On the side following a shared diagonal, the difference of the two
parallel increments is the slack. This fixes the sign for puzzle labels. -/
theorem grad_slack (g : Vtx → ℚ) (p : Vtx) (t : Fin 3) :
    grad g p (t+1) - grad g (adj (across p t) (t+1)) (t+1) =
      slack g (base p t) (dirZMod t) := by
  obtain ⟨j,i⟩ := p
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl|rfl|rfl <;>
    simp [show (1 : Fin 3) + 1 = 2 by decide, show (2 : Fin 3) + 1 = 0 by decide] <;> simp [grad, adj, across, base, dirZMod, slack_zero_apply,
    slack_one_apply, slack_two_apply] <;> ring

/-- A flat diagonal marks the two triangles paired in the incidence argument. -/
def Mark (n : ℕ) (f : Vtx → ℚ) (p : Vtx) (t : Fin 3) : Prop :=
  Flat n f (base p t) (dirZMod t)

/-- Both triangles of a marked pair belong to the grid. -/
theorem Mark.inside (ht : Mark n f p t) : Up n p ∧ Down n (across p t) :=
  interior_iff.mp ht.1

/-- At most one side of an up triangle is marked. -/
theorem unique_up (hf : SmallFlatspaces n f) (ht : Mark n f p t) (hd : Mark n f p d) :
    t = d := by
  obtain ⟨j,i⟩ := p
  obtain ⟨hj,hji,hi⟩ := ht.inside.1
  have h := hf.1 j i hj hji hi
  fin_cases t <;> fin_cases d <;> first | rfl |
    (simp [Mark, base, dirZMod] at ht hd; simp [ht, hd] at h <;> omega)

/-- At most one side of a down triangle is marked. -/
theorem unique_down (hf : SmallFlatspaces n f) (ht : Mark n f (adj q t) t)
    (hd : Mark n f (adj q d) d) : t = d := by
  obtain ⟨j,i⟩ := q
  have hq := ht.inside.2
  rw [across_adj] at hq
  have h := hf.2 j i hq.1 hq.2.1 hq.2.2
  fin_cases t <;> fin_cases d <;> first | rfl |
    (simp [Mark, adj, base, dirZMod] at ht hd; simp [ht, hd] at h <;> omega)

/-- A boundary side of the up triangle has both endpoints outside the interior. -/
theorem boundary_grad {g : Vtx → ℚ} (hg : ∀ v, v ∉ TriGrid.Inner n → g v = 0)
    (hp : Up n p) (hd : ¬ Down n (across p d)) : grad g p d = 0 := by
  fin_cases d <;> simp [grad, Up, Down, across] at hp hd ⊢ <;>
    apply sub_eq_zero.mpr <;> exact (hg _ (by simp [TriGrid.Inner]; omega)).trans
      (hg _ (by simp [TriGrid.Inner]; omega)).symm

/-- A signed edge assignment, indexed by the up triangle. -/
abbrev Field := Vtx → Fin 3 → ℚ

/-- Integrate from the left endpoint of each row, with zero extension. -/
def primitive (n : ℕ) (x : Field) (p : Vtx) : ℚ :=
  if p ∈ Tri n then ∑ j ∈ range p.1.toNat, x (j,p.2-1) 2 else 0

/-- The primitive realizes every horizontal increment. -/
theorem primitive_horiz {x : Field} (hp : Up n p) :
    grad (primitive n x) p 2 = x p 2 := by
  obtain ⟨j,i⟩ := p
  simp only [Up] at hp
  have h1 : (j+1,i+1) ∈ Tri n := by simp [Tri]; omega
  have h2 : (j,i+1) ∈ Tri n := by simp [Tri]; omega
  simp [grad, primitive, h1, h2, show (j+1).toNat = j.toNat + 1 by omega,
    sum_range_succ, Int.toNat_of_nonneg hp.1]

/-- Zero exterior increments and zero circulation around all triangles
give a height variation supported on the interior. Propagate the vertical
increments across each strip via its alternating up and down triangles. -/
theorem integrate (x : Field)
    (hb : ∀ p d, Up n p → ¬ Down n (across p d) → x p d = 0)
    (hu : ∀ p, Up n p → ∑ d, x p d = 0)
    (hd : ∀ q, Down n q → ∑ d, x (adj q d) d = 0) :
    (∀ v, v ∉ TriGrid.Inner n → primitive n x v = 0) ∧
    ∀ p, Up n p → ∀ d, grad (primitive n x) p d = x p d := by
  let g := primitive n x
  have hv (j i : ℤ) (hj : 0 ≤ j) (hji : j ≤ i) (hi : i < n) :
      grad g (j,i) 0 = x (j,i) 0 := by
    induction j, hj using Int.leInduction with
    | base =>
      rw [hb _ _ ⟨le_rfl,hji,hi⟩ (by simp [Down, across])]
      simp [g, grad, primitive]
    | succ j hj ih =>
      have hp : Up n (j,i) := ⟨hj, by omega, hi⟩
      have hq : Down n (j,i) := ⟨hj, by omega, hi⟩
      have a := grad_up g (j,i)
      have b := grad_down g (j,i)
      have c := hu _ hp
      have e := hd _ hq
      have l := ih (by omega)
      have r : grad g (j,i) 2 = x (j,i) 2 := primitive_horiz hp
      have s : grad g (adj (j,i) 2) 2 = x (adj (j,i) 2) 2 := primitive_horiz (hq.adj_up 2)
      simp only [Fin.sum_univ_three] at a b c e
      change grad g (j,i) 0 + _ + _ = _ at a
      change grad g (j+1,i) 0 + grad g (j,i) 1 + _ = _ at b
      change x (j+1,i) 0 + x (j,i) 1 + _ = _ at e
      linarith only [a,b,c,e,l,r,s]
  have he (p : Vtx) (hp : Up n p) (d : Fin 3) : grad g p d = x p d := by
    have h0 := hv _ _ hp.1 hp.2.1 hp.2.2
    have h2 : grad g p 2 = x p 2 := primitive_horiz hp
    fin_cases d
    · exact h0
    · have a := grad_up g p
      have b := hu _ hp
      rw [Fin.sum_univ_three, h0, h2] at a
      rw [Fin.sum_univ_three] at b
      exact add_right_cancel (add_left_cancel (by
        rw [add_assoc] at a b
        exact a.trans b.symm : x p 0 + (grad g p 1 + x p 2) = _))
    · exact h2
  refine ⟨?_, he⟩
  have hdiag (i : ℤ) (hi : 0 ≤ i) (hin : i ≤ n) : g (i,i) = 0 := by
    induction i, hi using Int.leInduction with
    | base => simp [g, primitive]
    | succ i hi ih =>
      have hp : Up n (i,i) := ⟨hi,le_rfl,by omega⟩
      have H := (he _ hp 1).trans (hb _ _ hp (by simp [Down, across]))
      exact (sub_eq_zero.mp (show g (i,i) - g (i+1,i+1) = 0 from H)).symm.trans (ih (by omega))
  rintro ⟨j,i⟩ hv
  by_cases h : (j,i) ∈ Tri n
  · simp [TriGrid.Inner] at hv
    have hbnd := h
    simp [Tri] at h
    by_cases hj : j = 0
    · simp [primitive, hj]
    by_cases heq : j = i
    · subst j; exact hdiag i (by omega) (by omega)
    have hi : i = n := by omega
    simp only [primitive, hbnd, ite_true]
    refine sum_eq_zero fun k hk => hb _ _ ?_ ?_ <;>
      simp [mem_range, Up, Down, across] at hk ⊢ <;> omega
  · simp [primitive, h]

end Hive.Grid
