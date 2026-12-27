import StanleyConj.HookRibbonMatchingBalance
import StanleyConj.HookRibbonDistanceMinors

/-!
# The two matching counts after off-block specialization

The special matrix has nonzero entries precisely on the union of the two
matchings. Its two triangular restrictions are partial matching
matrices. Any point of the family over a field extension that preserves
nonvanishing at the special point and kills the off-block entries
therefore gives the count equality of *Exact prefix and circular
counts*, §5 (unpublished `prefix_count.md` at `6ea539c`).

The specialization is an explicit hypothesis here. It can depend
on the chosen closed traversal.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p a b : ℕ} {S T : Finset (LSite p)}

open Matrix MvPolynomial

/-- The two lists of `A`-arrows belong to opposite triangles. -/
theorem matching_triangles (S T : Finset (LSite p)) (c r : Fin p) :
    ((c,r) ∈ upperA S → c ≤ r) ∧ ((c,r) ∈ lowerA T → r < c) := by
  constructor
  · intro he
    have hlt := ((label_matching S).arc _ (mem_filter.mp he).2).1
    simp only at hlt
    omega
  · intro he
    have hlt := ((label_matching T).arc _ (mem_filter.mp he).2).1
    simp only [Fin.val_rev] at hlt
    omega

/-- There are no repeated rows or columns among first-line arrows. -/
theorem upperA_injective (S : Finset (LSite p)) :
    Set.InjOn Prod.fst (↑(upperA S) : Set (Fin p × Fin p)) ∧
      Set.InjOn Prod.snd (↑(upperA S) : Set (Fin p × Fin p)) := by
  constructor
  · rintro ⟨i,j⟩ hx ⟨u,v⟩ hy eq
    change i = u at eq
    have e := List.inj_on_of_nodup_map (label_matching S).starts
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 (by simp only [eq])
    simp only [Prod.mk.injEq] at e
    exact Prod.ext eq (Fin.ext (by dsimp at *; omega))
  · rintro ⟨i,j⟩ hx ⟨u,v⟩ hy eq
    change j = v at eq
    have e := List.inj_on_of_nodup_map (label_matching S).ends
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 (by simp only [eq])
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Fin.ext (by dsimp at *; omega)) eq

/-- There are no repeated rows or columns after reflection either. -/
theorem lowerA_injective (T : Finset (LSite p)) :
    Set.InjOn Prod.fst (↑(lowerA T) : Set (Fin p × Fin p)) ∧
      Set.InjOn Prod.snd (↑(lowerA T) : Set (Fin p × Fin p)) := by
  constructor
  · rintro ⟨i,j⟩ hx ⟨u,v⟩ hy eq
    change i = u at eq
    have e := List.inj_on_of_nodup_map (label_matching T).starts
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 (by simp only [eq])
    simp only [Prod.mk.injEq] at e
    exact Prod.ext eq (Fin.rev_injective (Fin.ext (by dsimp at *; omega)))
  · rintro ⟨i,j⟩ hx ⟨u,v⟩ hy eq
    change j = v at eq
    have e := List.inj_on_of_nodup_map (label_matching T).ends
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 (by simp only [eq])
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Fin.rev_injective (Fin.ext (by dsimp at *; omega))) eq

variable {ι K : Type*} [Field K] {u : ι} {A : Fin p → Fin p → ι} {w : ι → K}

/-- At parameter zero the two distance rescalings select the two
matching matrices, independently of the nonzero entry weights. -/
theorem matchingMinors_at_zero (h0 : w u = 0)
    (hw : ∀ c r, w (A r c) ≠ 0 ↔ (c,r) ∈ upperA S ∪ lowerA T) :
    MatchingMinors (distanceMatrix (triangleDistance true) u A w) (upperA S) ∧
    MatchingMinors (distanceMatrix (triangleDistance false) u A w) (lowerA T) := by
  have h (c r : Fin p) := matching_triangles S T c r
  constructor
  · apply matchingMinors_of_support _ (upperA_injective S).1 (upperA_injective S).2
    intro c r
    by_cases hc : c ≤ r
    · have hn : (c,r) ∉ lowerA T := fun e => (not_lt.mpr hc) ((h c r).2 e)
      have hd : triangleDistance true r c = 0 := by simp [triangleDistance]; omega
      simp [distanceMatrix,hd,hw,hn]
    · have hn : (c,r) ∉ upperA S := fun e => hc ((h c r).1 e)
      have hd : triangleDistance true r c ≠ 0 := by simp [triangleDistance]; omega
      simp [distanceMatrix,h0,zero_pow hd,hn]
  · apply matchingMinors_of_support _ (lowerA_injective T).1 (lowerA_injective T).2
    intro c r
    by_cases hc : r < c
    · have hn : (c,r) ∉ upperA S := fun e => (not_le.mpr hc) ((h c r).1 e)
      have hd : triangleDistance false r c = 0 := by simp [triangleDistance]; omega
      simp [distanceMatrix,hd,hw,hn]
    · have hn : (c,r) ∉ lowerA T := fun e => hc ((h c r).2 e)
      have hd : triangleDistance false r c ≠ 0 := by simp [triangleDistance]; omega
      simp [distanceMatrix,h0,zero_pow hd,hn]

/-- **Block balance over the generic field.** It suffices to set
to zero the entries from outside the chosen columns into the rows
of the traversal, preserving equations of the family, nonvanishing
at the special point and a nonzero value of the parameter. The
family need only satisfy the rank bound on `A`. -/
theorem balance_of_distance_specialization {F : Type*} [Field F] [Algebra K F]
    (hp : p = a+b+1) (hs : S ∈ supports p a b) (ht : T ∈ supports p b a)
    (C : Finset (Fin p)) (J : ↥C → Fin p) (σ : Equiv.Perm (↥C))
    (top : ∀ i : ↥C, arcAt p (label S) i.val.val (J i).val)
    (bot : ∀ i : ↥C, arcAt p (label T) (J i).val (σ i).val.val)
    {V : Set (ι → K)} (hr : ∀ x ∈ V, (distanceMatrix matrixDistance u A x).rank ≤ a)
    (h0 : w u = 0) (hw : ∀ c r, w (A r c) ≠ 0 ↔ (c,r) ∈ upperA S ∪ lowerA T)
    {z : ι → F} (he : ∀ f ∈ vanishingIdeal K V, aeval z f = 0)
    (hb : ∀ i, ∀ c ∉ C, z (A (J i).rev c) = 0)
    (hu : z u ≠ 0) (hz : ∀ f : MvPolynomial ι K, aeval w f ≠ 0 → aeval z f ≠ 0) :
    (univ.filter fun i : ↥C => i.val.val + (J i).val < p).card =
      (univ.filter fun i : ↥C => p ≤ (J i).val + (σ i).val.val).card := by
  obtain ⟨h₁,h₂⟩ := matchingMinors_at_zero h0 hw
  apply balance_of_matching_minors hp hs ht C J σ top bot (distance_rank_le u A hr he)
    (h₁.lift_distance hu hz) (h₂.lift_distance hu hz)
  intro i c hc
  simp [distanceMatrix, hb i c hc]

end SymFun.HookRibbon.Circular.Tours
