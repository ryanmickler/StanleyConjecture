import StanleyConj.UnionBallotCancel

/-!
# Orthogonal complementation on the unread Jordan blocks

Section 4 of `notes/skew_flag_lr/reflection.md` (2ef7c244).
Identify the operation on each block of a paired coordinate flag with
orthogonal complementation in the space of unread single columns.
Use integral column numbers in the original diagram and extend vectors
by zero outside the block. The pairing is complex bilinear.
-/

noncomputable section
namespace UnionCorr.Horizontal.Ballot
open Finset

/-- Coordinate subspace on the columns from b up to but excluding u. -/
def intervalSpace (b u : ℤ) : Submodule ℂ (ℤ → ℂ) where
  carrier := {v | ∀ j, v j ≠ 0 → b ≤ j ∧ j < u}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw j hj
    by_cases h : v j = 0
    · exact hw j (by simpa [h] using hj)
    · exact hv j h
  smul_mem' := by
    intro c v hv j hj
    exact hv j (fun h => hj (by simp [h]))

/-- Multiplication by x shifts a basis vector right and kills the last one. -/
def shift (u : ℤ) (v : ℤ → ℂ) (j : ℤ) : ℂ := if j < u then v (j-1) else 0

/-- Every rightmost interval gives an invariant subspace. -/
theorem shift_mem {b u : ℤ} {v : ℤ → ℂ} (h : v ∈ intervalSpace b u) :
    shift u v ∈ intervalSpace b u := by
  intro j hj
  unfold shift at hj
  split at hj
  · have := h (j-1) hj
    omega
  · exact False.elim (hj rfl)

/-- Anti-diagonal form on a single unread block. -/
def pairing (l u : ℤ) (v w : ℤ → ℂ) := ∑ j ∈ Ico l u, v j * w (l+u-1-j)

/-- In the unread block the perpendicular to a rightmost interval
is the rightmost interval of complementary dimension. -/
theorem perpendicular {l u b : ℤ} (hu : b ≤ u) (w : ℤ → ℂ) :
    w ∈ intervalSpace (l+u-b) u ↔
    w ∈ intervalSpace l u ∧ ∀ v ∈ intervalSpace b u, pairing l u v w = 0 := by
  constructor
  · intro hw
    constructor
    · intro j hj
      have := hw j hj
      omega
    · intro v hv
      apply sum_eq_zero
      intro j _
      by_cases hj : v j = 0
      · rw [hj,zero_mul]
      have := hv j hj
      have hz : w (l+u-1-j) = 0 := by
        by_contra h
        have := hw _ h
        omega
      rw [hz,mul_zero]
  · rintro ⟨hw,h⟩ j hj
    obtain ⟨ha,hb⟩ := hw j hj
    refine ⟨?_,hb⟩
    by_contra! ht
    let k := l+u-1-j
    have hk : k ∈ Ico l u := mem_Ico.mpr (by unfold k; omega)
    have hv : (Pi.single k (1 : ℂ) : ℤ → ℂ) ∈ intervalSpace b u := by
      intro t ht'
      by_cases he : t = k
      · unfold k at he; omega
      · exact False.elim (ht' (Pi.single_eq_of_ne he _))
    have he := h _ hv
    rw [pairing,sum_eq_single_of_mem k hk,Pi.single_eq_same,one_mul,
      show l+u-1-k = j by unfold k; omega] at he
    · exact hj he
    · intro t _ ht'
      rw [Pi.single_eq_of_ne ht',zero_mul]

/-- At the first violation only the unread part of that row remains.
Subsequent rows contribute their entire single-column interval. -/
def unreadEnd (A : Grid) (r i p : ℕ) : ℤ :=
  if p = r then A p (i+1) + excess A r i - 1 else hi A i p

/-- The sign-reversing partner in the determinant actually takes the
orthogonal complement on every unread block. The intermediate boundary
is the first column labelled i+1 on the single-column interval. -/
theorem mate_perpendicular {μ ν lam : YoungDiagram} {n r i : ℕ} {t s : Term μ ν lam n}
    (m : Mate t s) (f : First t.2.val n r i) (p : ℕ) (hp : r ≤ p) (w : ℤ → ℂ) :
    let A := t.2.val
    let u := unreadEnd A r i p
    w ∈ intervalSpace (s.2.val p (i+1)) u ↔
      w ∈ intervalSpace (lo A i p) u ∧
        ∀ v ∈ intervalSpace (A p (i+1)) u, pairing (lo A i p) u v w = 0 := by
  obtain ⟨a,b,g,_,he⟩ := m
  obtain ⟨rfl,rfl⟩ := f.unique g
  have hb := bounds t.2.prop.1.toInterlaces i p
  have hd := f.bad
  have hu : t.2.val p (i+1) ≤ unreadEnd t.2.val r i p := by
    unfold unreadEnd
    split <;> omega
  dsimp only
  rw [← perpendicular (l := lo t.2.val i p) hu, he, reflect, ite_eq_left rfl]
  have hm : middle t.2.val r i p = lo t.2.val i p + unreadEnd t.2.val r i p -
      t.2.val p (i+1) := by
    unfold middle unreadEnd
    split_ifs <;> omega
  rw [hm]

end UnionCorr.Horizontal.Ballot
