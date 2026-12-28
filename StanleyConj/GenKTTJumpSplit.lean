import StanleyConj.GenKTTAdapted

/-!
# Splitting incidence planes along two interleaved summands

This is the two-summand step of “Simultaneous choice of flags” in
`notes/geometric_ktt/horn_separation.md`, §5. For a plane `W` in a direct sum, take its
intersection with the first summand and its projection to the second. Their direct sum,
`splitPlane`, has the same dimension as `W`. It replaces the limit of `W` under a one-parameter
subgroup in the written argument. Rank-nullity on the intersections with the prefixes of a flag
shows that the jumps of `splitPlane` are no later than those of `W`.

Each prefix of an interleaved frame is the direct sum of the spans of its rows in the two
summands. If the interleaving preserves the order within each summand, the jumps of the split
plane are the jumps of its two parts, at the interleaved positions.
-/

noncomputable section

open Module

namespace UnionCorr.KTT.FlagSplit

open StanleySmooth.Horn.Flags

variable {ι α β κ : Type} {T : Pattern ι κ} {U : Pattern α κ} {V : Pattern β κ}
  {n a b : ℕ} (D : FlagSplit T U V)

/-- Write a row vector in the two coordinate blocks of the splitting. -/
def blockCoords : (ι → ℂ) ≃ₗ[ℂ] (α → ℂ) × (β → ℂ) :=
  (LinearEquiv.piCongrLeft ℂ (fun _ : ι => ℂ) D.coord).symm.trans
    (LinearEquiv.sumArrowLequivProdArrow α β ℂ ℂ)

/-- The part of `W` in the first summand, in the coordinates of that summand. -/
def leftPlane (W : Submodule ℂ (ι → ℂ)) : Submodule ℂ (α → ℂ) :=
  (W.map D.blockCoords.toLinearMap).comap (LinearMap.inl ℂ _ _)

/-- The projection of `W` to the second summand, in its own coordinates. -/
def rightPlane (W : Submodule ℂ (ι → ℂ)) : Submodule ℂ (β → ℂ) :=
  (W.map D.blockCoords.toLinearMap).map (LinearMap.snd ℂ _ _)

/-- The direct sum of the intersection and the projection, in the original ambient coordinates. It
does not depend on the flags. -/
def splitPlane (W : Submodule ℂ (ι → ℂ)) : Submodule ℂ (ι → ℂ) :=
  ((D.leftPlane W).prod (D.rightPlane W)).comap D.blockCoords.toLinearMap

/-- In block coordinates the split plane is the product of the two local planes. -/
theorem map_splitPlane (W : Submodule ℂ (ι → ℂ)) :
    (D.splitPlane W).map D.blockCoords.toLinearMap =
      (D.leftPlane W).prod (D.rightPlane W) :=
  Submodule.map_comap_eq_of_surjective D.blockCoords.surjective _

section Dimensions

variable [Fintype α] [Fintype β]

/-- Rank-nullity for the projection on the second factor of a subspace of
a product. The kernel identifies with the inverse image under the first inclusion. -/
private theorem finrank_blocks (S : Submodule ℂ ((α → ℂ) × (β → ℂ))) :
    finrank ℂ S = finrank ℂ (S.comap (LinearMap.inl ℂ _ _)) +
      finrank ℂ (S.map (LinearMap.snd ℂ _ _)) := by
  let l := LinearMap.inl ℂ (α → ℂ) (β → ℂ)
  let r := LinearMap.snd ℂ (α → ℂ) (β → ℂ)
  have h := (r.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  have hl := (Submodule.equivMapOfInjective l LinearMap.inl_injective (S.comap l)).finrank_eq
  rw [Submodule.map_comap_eq, inf_comm] at hl
  rw [← h, add_comm, LinearMap.ker_snd, ← hl]

/-- The dimension of a product subspace is the sum of its two dimensions. -/
private theorem finrank_product (L : Submodule ℂ (α → ℂ)) (R : Submodule ℂ (β → ℂ)) :
    finrank ℂ (L.prod R) = finrank ℂ L + finrank ℂ R := by
  rw [finrank_blocks, Submodule.prod_comap_inl, Submodule.prod_map_snd]

/-- The two local dimensions add to the original plane dimension. -/
theorem finrank_leftPlane_add_rightPlane (W : Submodule ℂ (ι → ℂ)) :
    finrank ℂ (D.leftPlane W) + finrank ℂ (D.rightPlane W) = finrank ℂ W :=
  (finrank_blocks (W.map D.blockCoords.toLinearMap)).symm.trans
    (D.blockCoords.finrank_map_eq W)

/-- Splitting along the two summands preserves the dimension of the plane. -/
theorem finrank_splitPlane (W : Submodule ℂ (ι → ℂ)) :
    finrank ℂ (D.splitPlane W) = finrank ℂ W := by
  rw [← D.blockCoords.finrank_map_eq (D.splitPlane W), D.map_splitPlane,
    finrank_product, D.finrank_leftPlane_add_rightPlane]

/-- Intersecting the split plane with any direct sum gives the sum of the
two local intersection dimensions. -/
theorem finrank_splitPlane_inf (W P : Submodule ℂ (ι → ℂ))
    {L : Submodule ℂ (α → ℂ)} {R : Submodule ℂ (β → ℂ)}
    (hP : P.map D.blockCoords.toLinearMap = L.prod R) :
    finrank ℂ (D.splitPlane W ⊓ P : Submodule ℂ (ι → ℂ)) =
      finrank ℂ (D.leftPlane W ⊓ L : Submodule ℂ (α → ℂ)) +
      finrank ℂ (D.rightPlane W ⊓ R : Submodule ℂ (β → ℂ)) := by
  rw [← D.blockCoords.finrank_map_eq, Submodule.map_inf _ D.blockCoords.injective,
    D.map_splitPlane, hP, Submodule.prod_inf_prod, finrank_product]

/-- Splitting a plane does not decrease the dimension of its intersection with a direct sum `P`.
The first part of `W ⊓ P` is the intersection of the first parts, and its projection is contained
in the intersection of the projections. Rank-nullity then gives the bound. -/
theorem finrank_inf_le_splitPlane_inf (W P : Submodule ℂ (ι → ℂ))
    {L : Submodule ℂ (α → ℂ)} {R : Submodule ℂ (β → ℂ)}
    (hP : P.map D.blockCoords.toLinearMap = L.prod R) :
    finrank ℂ (W ⊓ P : Submodule ℂ (ι → ℂ)) ≤
      finrank ℂ (D.splitPlane W ⊓ P : Submodule ℂ (ι → ℂ)) := by
  rw [D.finrank_splitPlane_inf W P hP, ← D.finrank_leftPlane_add_rightPlane (W ⊓ P)]
  apply Nat.add_le_add
  · rw [leftPlane, Submodule.map_inf _ D.blockCoords.injective, hP,
      Submodule.comap_inf, Submodule.prod_comap_inl]
    exact le_rfl
  · apply Submodule.finrank_mono
    rw [rightPlane, Submodule.map_inf _ D.blockCoords.injective, hP]
    exact Submodule.map_inf_le _ |>.trans (by rw [Submodule.prod_map_snd]; exact le_rfl)

end Dimensions

/-- The two components of a row vector are its restrictions to the two
ambient coordinate blocks. -/
theorem blockCoords_apply (x : ι → ℂ) :
    D.blockCoords x = (fun i => x (D.coord (.inl i)), fun j => x (D.coord (.inr j))) := rfl

/-- A row from the first frame has zero second component. -/
theorem blockCoords_join_inl (F : Frames α) (G : Frames β) (s : Side) (i : α) :
    D.blockCoords (D.join F G s (D.rows s (.inl i))) =
      LinearMap.inl ℂ (α → ℂ) (β → ℂ) (F s i) := by
  rw [blockCoords_apply, LinearMap.inl_apply]
  ext <;> simp [join]

/-- A row from the second frame has zero first component. -/
theorem blockCoords_join_inr (F : Frames α) (G : Frames β) (s : Side) (j : β) :
    D.blockCoords (D.join F G s (D.rows s (.inr j))) =
      LinearMap.inr ℂ (α → ℂ) (β → ℂ) (G s j) := by
  rw [blockCoords_apply, LinearMap.inr_apply]
  ext <;> simp [join]

/-- The span of the rows of one summand whose positions in the interleaved list are less than `k`.
These positions need not be consecutive. -/
def rowsBefore (F : Matrix α α ℂ) (p : α → Fin n) (k : ℕ) : Submodule ℂ (α → ℂ) :=
  Submodule.span ℂ (F '' {i | (p i).val < k})

/-- In block coordinates, every prefix of an interleaved list is the direct sum of the spans of
the rows of the two summands which it contains. The order `e` on the parent labels is
arbitrary. -/
theorem map_flagPrefix_join (F : Frames α) (G : Frames β) (s : Side) (e : ι ≃ Fin n) (k : ℕ) :
    (flagPrefix (D.join F G s) e k).map D.blockCoords.toLinearMap =
      (rowsBefore (F s) (fun i => e (D.rows s (.inl i))) k).prod
        (rowsBefore (G s) (fun j => e (D.rows s (.inr j))) k) := by
  unfold flagPrefix rowsBefore
  rw [Submodule.map_span, ← LinearMap.span_inl_union_inr]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    obtain ⟨i | j, rfl⟩ := (D.rows s).surjective i
    · exact Or.inl ⟨_, ⟨i, hi, rfl⟩, (D.blockCoords_join_inl F G s i).symm⟩
    · exact Or.inr ⟨_, ⟨j, hi, rfl⟩, (D.blockCoords_join_inr F G s j).symm⟩
  · rintro (⟨_, ⟨i, hi, rfl⟩, rfl⟩ | ⟨_, ⟨j, hj, rfl⟩, rfl⟩)
    · exact ⟨_, ⟨D.rows s (.inl i), hi, rfl⟩, D.blockCoords_join_inl F G s i⟩
    · exact ⟨_, ⟨D.rows s (.inr j), hj, rfl⟩, D.blockCoords_join_inr F G s j⟩

/-- For a local list in its original order, the two global cutoffs on
either side of a row give the two local prefixes at that row. -/
private theorem rowsBefore_at_row (F : Matrix α α ℂ) (p : α → Fin n) (l : α ≃ Fin a)
    (h : ∀ i j, p i < p j ↔ l i < l j) (i : α) :
    rowsBefore F p (p i).val = flagPrefix F l (l i).val ∧
      rowsBefore F p ((p i).val + 1) = flagPrefix F l ((l i).val + 1) := by
  have h₁ : {j | (p j).val < (p i).val} = {j | (l j).val < (l i).val} := by
    ext j
    exact h j i
  have h₂ : {j | (p j).val < (p i).val + 1} = {j | (l j).val < (l i).val + 1} := by
    ext j
    simp only [Set.mem_ofPred_eq, Nat.lt_succ_iff, ← not_lt]
    exact (h i j).not
  simp only [rowsBefore, flagPrefix, h₁, h₂, and_self]

/-- At a position occupied by the other summand this span is unchanged. -/
private theorem rowsBefore_skip (F : Matrix α α ℂ) (p : α → Fin n) (k : Fin n)
    (h : ∀ i, p i ≠ k) : rowsBefore F p (k.val + 1) = rowsBefore F p k.val := by
  have he : {j | (p j).val < k.val + 1} = {j | (p j).val < k.val} := by
    ext j
    have hj : (p j).val ≠ k.val := fun hp => h j (Fin.ext hp)
    simp only [Set.mem_ofPred_eq]
    omega
  rw [rowsBefore, rowsBefore, he]

variable [Fintype α] [Fintype β]

/-- The jumps of the split plane are no later than those of `W`: for every prefix, the
intersection with the split plane has at least the dimension of the intersection with `W`. The
split plane is the same for all sides `s` and all orders `e`. -/
theorem finrank_inf_flagPrefix_le_splitPlane (W : Submodule ℂ (ι → ℂ))
    (F : Frames α) (G : Frames β) (s : Side) (e : ι ≃ Fin n) (k : ℕ) :
    finrank ℂ (W ⊓ flagPrefix (D.join F G s) e k : Submodule ℂ (ι → ℂ)) ≤
      finrank ℂ (D.splitPlane W ⊓ flagPrefix (D.join F G s) e k : Submodule ℂ (ι → ℂ)) :=
  D.finrank_inf_le_splitPlane_inf W _ (D.map_flagPrefix_join F G s e k)

/-- The dimension of the intersection of the split plane with a prefix is the sum of the
dimensions for the two summands, taken over their rows in that prefix. -/
theorem finrank_splitPlane_inf_flagPrefix (W : Submodule ℂ (ι → ℂ))
    (F : Frames α) (G : Frames β) (s : Side) (e : ι ≃ Fin n) (k : ℕ) :
    finrank ℂ (D.splitPlane W ⊓ flagPrefix (D.join F G s) e k : Submodule ℂ (ι → ℂ)) =
      finrank ℂ (D.leftPlane W ⊓ rowsBefore (F s) (fun i => e (D.rows s (.inl i))) k :
        Submodule ℂ (α → ℂ)) +
      finrank ℂ (D.rightPlane W ⊓ rowsBefore (G s) (fun j => e (D.rows s (.inr j))) k :
        Submodule ℂ (β → ℂ)) :=
  D.finrank_splitPlane_inf W _ (D.map_flagPrefix_join F G s e k)

/-- Suppose the interleaving preserves the order of the rows of the first summand. Then the split
plane has a jump at such a row exactly when `leftPlane W` has a jump there in the first
summand. -/
theorem flagJump_splitPlane_inl_iff (W : Submodule ℂ (ι → ℂ)) (F : Frames α) (G : Frames β)
    (s : Side) (e : ι ≃ Fin n) (l : α ≃ Fin a)
    (hl : ∀ i j, e (D.rows s (.inl i)) < e (D.rows s (.inl j)) ↔ l i < l j) (i : α) :
    FlagJump (D.splitPlane W) (D.join F G s) e (D.rows s (.inl i)) ↔
      FlagJump (D.leftPlane W) (F s) l i := by
  obtain ⟨h₁, h₂⟩ := rowsBefore_at_row (F s) (fun j => e (D.rows s (.inl j))) l hl i
  have hs := rowsBefore_skip (G s) (fun j => e (D.rows s (.inr j)))
    (e (D.rows s (.inl i))) (fun j h => by cases (D.rows s).injective (e.injective h))
  rw [FlagJump, FlagJump, D.finrank_splitPlane_inf_flagPrefix,
    D.finrank_splitPlane_inf_flagPrefix, h₁, h₂, hs, Nat.add_lt_add_iff_right]

/-- Suppose the interleaving preserves the order of the rows of the second summand. Then the split
plane has a jump at such a row exactly when `rightPlane W` has a jump there in the second
summand. -/
theorem flagJump_splitPlane_inr_iff (W : Submodule ℂ (ι → ℂ)) (F : Frames α) (G : Frames β)
    (s : Side) (e : ι ≃ Fin n) (r : β ≃ Fin b)
    (hr : ∀ i j, e (D.rows s (.inr i)) < e (D.rows s (.inr j)) ↔ r i < r j) (j : β) :
    FlagJump (D.splitPlane W) (D.join F G s) e (D.rows s (.inr j)) ↔
      FlagJump (D.rightPlane W) (G s) r j := by
  obtain ⟨h₁, h₂⟩ := rowsBefore_at_row (G s) (fun i => e (D.rows s (.inr i))) r hr j
  have hs := rowsBefore_skip (F s) (fun i => e (D.rows s (.inl i)))
    (e (D.rows s (.inr j))) (fun i h => by cases (D.rows s).injective (e.injective h))
  rw [FlagJump, FlagJump, D.finrank_splitPlane_inf_flagPrefix,
    D.finrank_splitPlane_inf_flagPrefix, h₁, h₂, hs, Nat.add_lt_add_iff_left]

end UnionCorr.KTT.FlagSplit

namespace UnionCorr.KTT

open StanleySmooth.Horn.Flags

variable {ι : Type} {n : ℕ} [Fintype ι]

/-- The labels of the jumps of `W` among the first `k` rows in the order `e`. -/
def flagJumpsBefore (W : Submodule ℂ (ι → ℂ)) (F : Matrix ι ι ℂ)
    (e : ι ≃ Fin n) (k : ℕ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => (e i).val < k ∧ FlagJump W F e i

/-- A row belongs to `flagJumpsBefore` when its position is less than `k` and it is a jump of
`W`. -/
theorem mem_flagJumpsBefore (W : Submodule ℂ (ι → ℂ)) (F : Matrix ι ι ℂ)
    (e : ι ≃ Fin n) (k : ℕ) (i : ι) :
    i ∈ flagJumpsBefore W F e k ↔ (e i).val < k ∧ FlagJump W F e i := by
  classical
  simp [flagJumpsBefore]

/-- Adjoining one row increases the intersection dimension by zero or one.
The dimension formula for the sum with `W` bounds the increase by that
of the prefix span itself. -/
private theorem flagPrefix_step (W : Submodule ℂ (ι → ℂ)) (F : Matrix ι ι ℂ)
    (e : ι ≃ Fin n) (i : ι) :
    let r := fun k => finrank ℂ (W ⊓ flagPrefix F e k : Submodule ℂ (ι → ℂ))
    r (e i).val ≤ r ((e i).val + 1) ∧ r ((e i).val + 1) ≤ r (e i).val + 1 := by
  have hs : {j | (e j).val < (e i).val + 1} =
      insert i {j | (e j).val < (e i).val} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, ← e.injective.eq_iff, ← Fin.val_inj]
    omega
  let P := flagPrefix F e (e i).val
  let L := Submodule.span ℂ {F i}
  have hP : flagPrefix F e ((e i).val + 1) = L ⊔ P := by
    rw [flagPrefix, hs, Set.image_insert_eq (f := fun j => F j), Submodule.span_insert]
    rfl
  have hL : finrank ℂ L ≤ 1 := by
    by_cases hi : F i = 0
    · unfold L
      rw [hi, Submodule.span_zero_singleton, finrank_bot]
      exact Nat.zero_le _
    · exact (finrank_span_singleton hi).le
  dsimp only
  rw [hP]
  refine ⟨Submodule.finrank_mono (inf_le_inf_left _ le_sup_right), ?_⟩
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq W P
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq W (L ⊔ P)
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq L P
  have h₄ := Submodule.finrank_mono (sup_le_sup_left (show P ≤ L ⊔ P from le_sup_right) W)
  change finrank ℂ (W ⊓ (L ⊔ P) : Submodule ℂ (ι → ℂ)) ≤
    finrank ℂ (W ⊓ P : Submodule ℂ (ι → ℂ)) + 1
  omega

/-- The number of jumps among the first `k` rows is the dimension of the intersection of `W` with
their span. The rows need not be linearly independent. -/
theorem card_flagJumpsBefore (W : Submodule ℂ (ι → ℂ)) (F : Matrix ι ι ℂ)
    (e : ι ≃ Fin n) (k : ℕ) :
    (flagJumpsBefore W F e k).card =
      finrank ℂ (W ⊓ flagPrefix F e k : Submodule ℂ (ι → ℂ)) := by
  classical
  induction k with
  | zero =>
    have he : {i | (e i).val < 0} = (∅ : Set ι) := by ext; simp
    rw [flagPrefix, he, Set.image_empty (fun i => F i), Submodule.span_empty, inf_bot_eq,
      finrank_bot]
    simp [flagJumpsBefore]
  | succ k ih =>
    by_cases hk : k < n
    · let i := e.symm ⟨k, hk⟩
      have hi : (e i).val = k := by simp [i]
      have step := flagPrefix_step W F e i
      dsimp only at step
      rw [hi] at step
      have hj : ∀ j, (e j).val = k ↔ j = i := by
        intro j
        rw [← hi, Fin.val_inj, e.injective.eq_iff]
      by_cases h : FlagJump W F e i
      · have ha : flagJumpsBefore W F e (k+1) = insert i (flagJumpsBefore W F e k) := by
          ext j
          rw [Finset.mem_insert, mem_flagJumpsBefore, mem_flagJumpsBefore,
            Nat.lt_succ_iff, le_iff_lt_or_eq, hj]
          by_cases he : j = i <;> simp [he, h]
        have hn : i ∉ flagJumpsBefore W F e k := by simp [mem_flagJumpsBefore, hi]
        rw [ha, Finset.card_insert_of_notMem hn, ih]
        rw [FlagJump, hi] at h
        omega
      · have ha : flagJumpsBefore W F e (k+1) = flagJumpsBefore W F e k := by
          ext j
          rw [mem_flagJumpsBefore, mem_flagJumpsBefore, Nat.lt_succ_iff, le_iff_lt_or_eq, hj]
          by_cases he : j = i <;> simp [he, h]
        rw [ha, ih]
        rw [FlagJump, hi] at h
        omega
    · have hl (j : ι) : (e j).val < k := (e j).isLt.trans_le (by omega)
      have hl' (j : ι) : (e j).val < k+1 := Nat.lt_succ_of_lt (hl j)
      have he : {i | (e i).val < k + 1} = {i | (e i).val < k} := by
        ext i
        exact iff_of_true (hl' i) (hl i)
      have hp : flagPrefix F e (k+1) = flagPrefix F e k := by rw [flagPrefix, he]; rfl
      rw [hp, ← ih]
      simp [flagJumpsBefore, hl, hl']

/-- If the rows form a basis, the total number of jumps of `W` is the dimension of `W`. -/
theorem card_flagJumpsBefore_all [DecidableEq ι] (W : Submodule ℂ (ι → ℂ))
    (F : Matrix ι ι ℂ) (e : ι ≃ Fin n) (hF : F.det ≠ 0) :
    (flagJumpsBefore W F e n).card = finrank ℂ W := by
  have hf : flagPrefix F e n = ⊤ := by
    have he : {i | (e i).val < n} = Set.univ := Set.eq_univ_of_forall fun i => (e i).isLt
    rw [flagPrefix, he, Set.image_univ (f := fun i => F i)]
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi]
    exact F.rank_eq_finrank_span_row.symm.trans
      (F.rank_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hF)))
  rw [card_flagJumpsBefore, hf, inf_top_eq]

namespace FlagSplit

variable {α β κ : Type} {T : Pattern ι κ} {U : Pattern α κ} {V : Pattern β κ}
  {a b : ℕ} (D : FlagSplit T U V)

/-- Every prefix of an interleaved frame contains at least as many jumps of the split plane as of
`W`. This is the condition in §5 that the jumps are no later, stated for the sets of jumps. -/
theorem card_flagJumpsBefore_le_splitPlane [Fintype α] [Fintype β]
    (W : Submodule ℂ (ι → ℂ)) (F : Frames α) (G : Frames β)
    (s : Side) (e : ι ≃ Fin n) (k : ℕ) :
    (flagJumpsBefore W (D.join F G s) e k).card ≤
      (flagJumpsBefore (D.splitPlane W) (D.join F G s) e k).card := by
  rw [card_flagJumpsBefore, card_flagJumpsBefore]
  exact D.finrank_inf_flagPrefix_le_splitPlane W F G s e k

/-- A strictly increasing injection of diagram indices respects the two
input orders and also the reversed output order. -/
private theorem boxRowOrder_lt_iff (s : Side) (f : Fin a → Fin n) (hf : StrictMono f)
    (i j : Fin a) :
    boxRowOrder (Equiv.refl _) s (f i) < boxRowOrder (Equiv.refl _) s (f j) ↔
      boxRowOrder (Equiv.refl _) s i < boxRowOrder (Equiv.refl _) s j := by
  cases s with
  | left | right => exact hf.lt_iff_lt
  | out => exact Fin.rev_lt_rev.trans (hf.lt_iff_lt.trans Fin.rev_lt_rev.symm)

/-- For the row orders of the box patterns, the jumps of the split plane are the jumps of
`leftPlane W` and `rightPlane W` at the interleaved positions. This holds on both inputs and on
the output, where the order is reversed. The hypothesis is that both lists of rows keep their
order. For a row union it is supplied by `RowUnion.flagSplit_strictMono`. -/
theorem flagJump_splitPlane_box_iff {T : Pattern (Fin n) κ} {U : Pattern (Fin a) κ}
    {V : Pattern (Fin b) κ} (D : FlagSplit T U V) (W : Submodule ℂ (Fin n → ℂ))
    (F : Frames (Fin a)) (G : Frames (Fin b)) (s : Side)
    (h : StrictMono (fun i => D.rows s (.inl i)) ∧ StrictMono (fun j => D.rows s (.inr j))) :
    (∀ i, FlagJump (D.splitPlane W) (D.join F G s) (boxRowOrder (Equiv.refl _) s)
        (D.rows s (.inl i)) ↔ FlagJump (D.leftPlane W) (F s) (boxRowOrder (Equiv.refl _) s) i) ∧
    (∀ j, FlagJump (D.splitPlane W) (D.join F G s) (boxRowOrder (Equiv.refl _) s)
        (D.rows s (.inr j)) ↔ FlagJump (D.rightPlane W) (G s) (boxRowOrder (Equiv.refl _) s) j) :=
  ⟨D.flagJump_splitPlane_inl_iff W F G s _ _ (boxRowOrder_lt_iff s _ h.1),
   D.flagJump_splitPlane_inr_iff W F G s _ _ (boxRowOrder_lt_iff s _ h.2)⟩

end FlagSplit

end UnionCorr.KTT
