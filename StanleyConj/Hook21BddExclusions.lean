import StanleyConj.Hook21BddExchange

/-!
# Forbidden pairs of rays

These exchanges implement the edge exclusions of §5 of our
`notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026). For positive squares the
competing term uses an even edge. For negative squares the competing
term uses an odd edge, or just one square at a path endpoint.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice.Balance

open Finset Subdivision

variable {m : ℕ} {F : Finset (Index m)} {i j k l : Fin (m+1)}

/-- Any row of a positive square is at least every column index
of a positive square, in the numerical order on indices. -/
theorem Valid.lower (h : Valid F) (ha : (i,j) ≠ corner m) (hb : (k,l) ≠ corner m)
    (hi : Sum.inl (i,j) ∈ F) (hk : Sum.inl (k,l) ∈ F) (hij : j ≤ i) (hkl : l ≤ k) :
    l ≤ i := by
  have := (h.swap ha hb hi hk).2.2
  omega

/-- A strictly upper square cannot be the missing corner. -/
theorem upper_ne (h : i < j) : (i,j) ≠ corner m := by
  intro he
  simp only [corner, Prod.mk.injEq] at he
  rw [he.1, he.2] at h
  exact Fin.not_lt_zero _ h

/-- The row indices of all strictly upper squares lie strictly before
their column indices. -/
theorem Valid.upper (h : Valid F) (hi : Sum.inl (i,j) ∈ F) (hk : Sum.inl (k,l) ∈ F)
    (hij : i < j) (hkl : k < l) : i < l := by
  have := (h.swap (upper_ne hij) (upper_ne hkl) hi hk).2.2
  omega

/-- With the primary price of a square and an edge fixed, an exchange
cannot lower their secondary price. If the replacement would omit
the corner, it is already cheaper in the primary price. -/
private theorem compare_edge (h : Valid F) (ha : (i,j) ≠ corner m)
    (hi : Sum.inl (i,j) ∈ F) {e : Fin (m+1) ⊕ Fin m} (he : Sum.inr e ∈ F)
    (f : Fin (m+1) ⊕ Fin m) (k l : Fin (m+1))
    (hp : project m (atom (.inl (i,j)) + atom (.inr e)) =
      project m (square k l + atom (.inr f))) :
    min (2 * ((i.val:ℤ) - j.val) + 1) 0 + penalty (.inr e : Index m) ≤
      min (2 * ((k.val:ℤ) - l.val) + 1) 0 + penalty (.inr f : Index m) := by
  obtain ⟨hl, ht⟩ := h.pair hi he (add_nonneg (square_nonneg k l) (atom_nonneg _)) hp
  rw [map_add, map_add, primary_square ha, primary_edge, square_price, primary_edge] at hl
  have hne : (k,l) ≠ corner m := by
    intro hk
    rw [if_pos hk] at hl
    norm_num at hl
  specialize ht (by rw [map_add, map_add, primary_square ha, primary_edge,
    square_price, primary_edge, if_neg hne])
  rw [map_add, map_add, square_penalty ha, replacement_penalty, price_atom, price_atom] at ht
  exact_mod_cast ht

/-- A positive square forbids the odd edge touching its row. -/
theorem Valid.no_odd_row (h : Valid F) {a : Fin m}
    (hi : Sum.inl (a.castSucc,j) ∈ F) (hl : j ≤ a.castSucc) :
    Sum.inr (.inr a) ∉ F := by
  intro he
  have hn : (a.castSucc,j) ≠ corner m := by simp [corner]
  have hv := compare_edge h hn hi he (.inl a.succ) a.succ j
    (by rw [map_add, map_add, project_square_atom hn, project_odd, project_square,
      project_even]; abel)
  simp only [penalty, weight] at hv
  omega

/-- A positive square forbids the odd edge touching its column. -/
theorem Valid.no_odd_col (h : Valid F) {a : Fin m}
    (hi : Sum.inl (i,a.succ) ∈ F) (hl : a.succ ≤ i) : Sum.inr (.inr a) ∉ F := by
  intro he
  have hn : (i,a.succ) ≠ corner m := by simp [corner]
  have hv := compare_edge h hn hi he (.inl a.castSucc) i a.castSucc
    (by rw [map_add, map_add, project_square_atom hn, project_odd, project_square,
      project_even]; abel)
  simp only [penalty, weight] at hv
  omega

/-- An endpoint square and an even edge cannot be replaced by a
single square since that would decrease the primary price. -/
private theorem endpoint (h : Valid F) (hi : Sum.inl (i,j) ∈ F) (hl : i < j)
    (he : Sum.inr (.inl k) ∈ F) (u v : Fin (m+1))
    (hp : project m (atom (.inl (i,j)) + atom (.inr (.inl k))) = project m (square u v)) :
    False := by
  have hh := (h.pair hi he (square_nonneg u v) hp).1
  rw [map_add, primary_square (upper_ne hl), primary_edge, square_price] at hh
  split at hh <;> norm_num at hh

/-- A strictly upper square forbids the even edge at its row, including
the first column where the preceding odd edge is absent. -/
theorem Valid.no_even_row (h : Valid F) (hi : Sum.inl (i,j) ∈ F) (hl : i < j) :
    Sum.inr (.inl i) ∉ F := by
  intro he
  cases i using Fin.cases with
  | zero =>
    exact endpoint h hi hl he (Fin.last m) j
      (by rw [map_add, project_square_atom (upper_ne hl), project_even, project_square,
        row_last, col_zero]; abel)
  | succ a =>
    have hv := compare_edge h (upper_ne hl) hi he (.inr a) a.castSucc j
      (by rw [map_add, map_add, project_square_atom (upper_ne hl), project_even,
        project_square, project_odd]; abel)
    have hlt : a.castSucc < a.succ := Fin.castSucc_lt_succ
    simp only [penalty, weight] at hv
    omega

/-- A strictly upper square forbids the even edge at its column,
including the last column where the next odd edge is absent. -/
theorem Valid.no_even_col (h : Valid F) (hi : Sum.inl (i,j) ∈ F) (hl : i < j) :
    Sum.inr (.inl j) ∉ F := by
  intro he
  cases j using Fin.lastCases with
  | last =>
    exact endpoint h hi hl he i 0
      (by rw [map_add, project_square_atom (upper_ne hl), project_even, project_square,
        row_last, col_zero]; abel)
  | cast a =>
    have hv := compare_edge h (upper_ne hl) hi he (.inr a) i a.succ
      (by rw [map_add, map_add, project_square_atom (upper_ne hl), project_even,
        project_square, project_odd]; abel)
    have hlt : a.castSucc < a.succ := Fin.castSucc_lt_succ
    simp only [penalty, weight] at hv
    omega

end UnionCorr.Zeta.HookFan.Lattice.Balance
