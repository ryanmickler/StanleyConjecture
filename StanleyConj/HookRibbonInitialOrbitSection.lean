import StanleyConj.HookRibbonInitialOrbitIdeal

/-!
# Each matching orbit lies in the corresponding triangular section

Codex, `prefix_count.md` §4 at 6ea539c (unpublished). For one line the
marks and the rank bounds alone suffice. No hypothesis couples the two
lines.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix

variable {a b : ℕ}

section

variable {p : ℕ} {S : Finset (LSite p)} {M : LineBlocks p}

/-- In a pair supported on the allowed stack entries, every source
is marked and every target is unmarked. Thus no two arrows compose. -/
theorem StackSparse.products (h : StackSparse S M) (t : Bool) :
    M t * M (!t) = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply sum_eq_zero
  intro k _
  by_contra hn
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hn
  have hm := (h _ _ _ hy).2.1
  rw [Bool.not_not] at hm
  exact hm (h _ _ _ hx).1

/-- The marks bound the rank without any condition on the values
of the entries. -/
theorem StackSparse.rank_le (h : StackSparse S M) (t : Bool) :
    (M t).rank ≤ chainLenFrom S t 0 := by
  rw [← rank_transpose,← card_markedColumns]
  apply rank_le_card_of_support_subset
  intro i hi
  by_contra hn
  apply hi
  funext j
  change M t j i = 0
  by_contra hv
  exact hn (mem_filter.mpr ⟨mem_univ _,(h t i j hv).1⟩)

/-- Both local rank bounds are respected before converting the
reversed line back to physical coordinates. -/
theorem StackSparse.bounds (h : StackSparse S M) (hs : LineFace a b S) :
    (M false).rank ≤ a ∧ (M true).rank ≤ b := by
  obtain ⟨C,hC,h₁,_,e₁⟩ := Tours.longest S false 0
  obtain ⟨D,hD,h₂,_,e₂⟩ := Tours.longest S true 0
  exact ⟨(h.rank_le false).trans (e₁.ge.trans (hs.1 _ (mem_powerset.mpr hC) h₁)),
    (h.rank_le true).trans (e₂.ge.trans (hs.2.1 _ (mem_powerset.mpr hD) h₂))⟩

end

variable {S : Finset (LSite (a+b+1))} {pos : Bool} {x : NCoord (a+b+1) → ℂ}

/-- Reflection on the negative line interchanges the two matrices
and conjugates each by reversal of the indices. -/
theorem mem_Zset_of_stackSparse (h : StackSparse S (localBlocks pos x))
    (hs : LineFace (lineRank a b pos false) (lineRank a b pos true) S) :
    x ∈ Zset a b := by
  cases pos
  · let M := localBlocks false x
    have ha : matA x = (M true).submatrix Fin.revPerm Fin.revPerm := by
      ext i j
      change x (.A i j) = x (.A i.rev.rev j.rev.rev)
      rw [Fin.rev_rev,Fin.rev_rev]
    have hb : matB x = (M false).submatrix Fin.revPerm Fin.revPerm := by
      ext i j
      change x (.B i j) = x (.B i.rev.rev j.rev.rev)
      rw [Fin.rev_rev,Fin.rev_rev]
    have h₁ : M true * M false = 0 := h.products true
    have h₂ : M false * M true = 0 := h.products false
    change matA x * matB x = 0 ∧ matB x * matA x = 0 ∧ (matA x).rank ≤ a ∧ (matB x).rank ≤ b
    rw [ha,hb,submatrix_mul_equiv,submatrix_mul_equiv,h₁,h₂]
    exact ⟨rfl,rfl,(rank_submatrix_le _ _ _).trans (h.bounds hs).2,
      (rank_submatrix_le _ _ _).trans (h.bounds hs).1⟩
  · exact ⟨h.products false,h.products true,h.bounds hs⟩

/-- An independently weighted matching seed is a point of Z. -/
theorem lineSeed_mem_Zset (hs : LineFace (lineRank a b pos false) (lineRank a b pos true) S)
    (u : ℕ × ℕ → ℂˣ) : lineSeed pos (label S) u ∈ Zset a b := by
  apply mem_Zset_of_stackSparse _ hs
  intro t i j hn
  rw [localBlocks_seed] at hn
  exact stackAllowed_of_label (by by_contra hh; exact hn (ite_eq_right hh))

/-- The entire matching orbit in its own triangular section consists
of points of Z. On such points a line shear is actual conjugation. -/
theorem matchingOrbit_mem_Zset
    (hs : LineFace (lineRank a b pos false) (lineRank a b pos true) S)
    (hx : x ∈ matchingOrbit (a+b+1) pos (label S)) : x ∈ Zset a b := by
  obtain ⟨u,hu⟩ := hx
  induction hu with
  | base => exact lineSeed_mem_Zset hs _
  | @shear y hy t i j h z ih =>
    have hn : i ≠ j := by cases pos <;> simp [Towards] at h <;> omega
    convert shearPoint_mem t hn z ih using 1
    funext c
    simp only [lineShear,shearPoint]
    split
    next => rfl
    next hh =>
      have hm : y ∈ matchingOrbit (a+b+1) pos (label S) := ⟨u,hy⟩
      rw [matchingOrbit_zero hm _ hh,mul_zero]

end SymFun.HookRibbon.Circular
