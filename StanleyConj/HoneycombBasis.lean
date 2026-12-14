import StanleyConj.HoneycombRows

/-!
# Row differences and the spanning property

This proves the final spanning argument in `notes/stanley_8_5/canonical_diagram/canonical_diagram.md`
(6d4d077) directly from the recursion. In each shape the unit row of a
kept row without an exact hook agrees with the following unit modulo H.
At a split the two children can use the same difference by distributing
the arm according to the two width drops.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram

variable {n : ℕ} {T A B : Triple} (K : Type) [Field K]

/-- A row strictly beyond the common padding or immediately after it
has zero unit vector. -/
theorem unitRow_zero (s : Fin 3) {i : ℕ} (h : n ≤ i) :
    unitRow K n s i = 0 := by simp [unitRow, Nat.not_lt.mpr h]

/-- The unit row belongs to the kept space when its width drop is small
enough. The convention outside the padding requires no extra condition. -/
theorem unitRow_mem (T : Triple) (n a l : ℕ) (s : Fin 3) (i : ℕ)
    (h : T.d s i - T.d s (i+l) ≤ a) :
    unitRow K n s i ∈ eligible K n T a l := by
  intro r hr
  unfold unitRow
  split
  · rename_i hi
    exact Pi.single_eq_of_ne (show r ≠ (s, ⟨i,hi⟩) by rintro rfl; exact hr h) _
  · rfl

/-- The last possible leg of a box in a row is controlled by the
nonincreasing sequence of widths. -/
theorem Triple.anti (T : Triple) (s : Fin 3) {i j : ℕ} (h : i ≤ j) :
    T.d s j ≤ T.d s i := (T.part s).rowLen_anti _ _ h

/-- The two adjacent row vectors are both kept when the first row
cannot have a hook of exactly this type because its leg is too long. -/
theorem diff_mem_eligible (T : Triple) (n a l : ℕ) (s : Fin 3) (i : ℕ)
    (h : T.d s i - T.d s (i+l+1) ≤ a) :
    unitRow K n s i - unitRow K n s (i+1) ∈ eligible K n T a l := by
  have h₁ := T.anti s (show i+l ≤ i+l+1 by omega)
  have h₂ := T.anti s (show i ≤ i+1 by omega)
  exact Submodule.sub_mem _ (unitRow_mem K T n a l s i (by omega))
    (unitRow_mem K T n a l s (i+1) (by rw [show i+1+l = i+l+1 by omega]; omega))

/-- On a kept column a nonzero incidence entry forces the same entry
in the next row above whenever the width drop through l+1 rows is at most a. -/
theorem entry_step (T : Triple) (a l : ℕ) (s : Fin 3) (i k : Fin n)
    (hk : k.val = i.val + 1)
    (h : T.d s i - T.d s (i.val+l+1) ≤ a)
    (j : Row n) (hj : Kept T.dual l a j) :
    entry K T a l (s,i) j = entry K T a l (s,k) j := by
  obtain ⟨t,j⟩ := j
  by_cases ht : s = t
  · subst t
    have hc : (T.part s).colLen j - (T.part s).colLen (j.val+a) ≤ l := by
      simpa [Kept, Triple.d, rowLen_transpose] using hj
    have ha := T.anti s (show i.val ≤ k.val by omega)
    have hb := T.anti s (show i.val+l ≤ k.val+l by omega)
    have he : (j.val + a < T.d s i ∧ j.val < T.d s (i.val+l)) ↔
        (j.val + a < T.d s k ∧ j.val < T.d s (k.val+l)) := by
      refine ⟨fun ⟨hx, _⟩ => ?_, fun ⟨hx,hy⟩ => ⟨hx.trans_le ha, hy.trans_le hb⟩⟩
      have hy : j.val < T.d s (i.val+l+1) := by omega
      have hv := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr
        (show j.val < (T.part s).rowLen (i.val+l+1) from hy))
      have hz : k.val < (T.part s).colLen (j.val+a) := by omega
      exact ⟨mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hz),
        by rw [show k.val+l = i.val+l+1 by omega]; exact hy⟩
    simp only [entry, true_and, he]
  · simp [entry, ht]

/-- A unit row applied to the signed matrix reads precisely that row. -/
theorem pairing_unit (T : Triple) (a l : ℕ) (v : Rows K n) (s : Fin 3) (i : Fin n) :
    pairing K T a l (unitRow K n s i) v = rowForm K T a l v (s,i) := by
  simp [pairing, unitRow, Pi.single_apply]

/-- The incidence pairing kills the required differences on a dual node. -/
theorem diff_mem_polar {H : Submodule K (Rows K n)} (fit : T.Fits n)
    (a l : ℕ) (s : Fin 3) (i : ℕ) (h : T.d s i - T.d s (i+l+1) ≤ a)
    (hH : H ≤ eligible K n T.dual l a) :
    unitRow K n s i - unitRow K n s (i+1) ∈ polar K T a l H := by
  refine ⟨diff_mem_eligible K T n a l s i h, ?_⟩
  intro v hv
  have hs : ∀ u w : Rows K n, pairing K T a l (u-w) v =
      pairing K T a l u v - pairing K T a l w v := by
    intros
    simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hs, sub_eq_zero]
  by_cases hi : i < n
  · rw [pairing_unit K T a l v s ⟨i,hi⟩]
    by_cases hk : i+1 < n
    · rw [pairing_unit K T a l v s ⟨i+1,hk⟩]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : Kept T.dual l a j
      · rw [entry_step K T a l s ⟨i,hi⟩ ⟨i+1,hk⟩ rfl h j hj]
      · rw [hH hv j hj, mul_zero, mul_zero]
    · have he := (fit s (i+l+1) (by omega)).1
      have hz (j : Row n) : ¬ j.2.val + a < T.d s i := by omega
      rw [unitRow_zero K s (Nat.le_of_not_lt hk)]
      simp [pairing, rowForm, entry, hz]
  · rw [unitRow_zero K s (Nat.le_of_not_lt hi), unitRow_zero K s (by omega)]

/-- Every adjacent difference outside the exact hook rows is a relation.
The assertion is independent of the choice of tree and of the field. -/
theorem diff_mem (t : Tree n T) (a l : ℕ) (s : Fin 3) (i : ℕ)
    (h : T.d s i - T.d s (i+l+1) ≤ a) :
    unitRow K n s i - unitRow K n s (i+1) ∈ relations K t a l := by
  induction t generalizing a l with
  | @leaf T hc fit small =>
    rw [relations, leafSpace]
    split
    · rename_i hz
      obtain ⟨rfl,rfl⟩ := hz
      have he : T.d s i = T.d s (i+1) := by
        have ha := T.anti s (show i ≤ i+1 by omega)
        simp only [Nat.add_zero] at h
        omega
      have step (j : ℕ) :
          (∑ r : Row n, (T.d r.1 r.2 : K) • LinearMap.proj r :
            (Rows K n) →ₗ[K] K) (unitRow K n s j) = (T.d s j : K) := by
        by_cases hj : j < n
        · simp [LinearMap.sum_apply, unitRow, hj, Pi.single_apply]
        · simp [unitRow, hj, (fit s j (by omega)).1]
      rw [LinearMap.mem_ker, map_sub, step, step, he, sub_self]
    · exact diff_mem_eligible K T n a l s i h
  | @split T A B _ _ cut x y hx hy =>
    rw [relations, convolution]
    let b := A.d s i - A.d s (i+l+1)
    rw [cut.widths, cut.widths] at h
    have h₁ := A.anti s (show i ≤ i+l+1 by omega)
    have h₂ := B.anti s (show i ≤ i+l+1 by omega)
    have hb : b ≤ a := by unfold b; omega
    exact Submodule.mem_iSup_of_mem (⟨b,by omega⟩ : Fin (a+1))
      ⟨hx b l le_rfl, hy (a-b) l (by unfold b; omega)⟩
  | dual _ fit x _ =>
    rw [relations]
    exact diff_mem_polar K fit a l s i h (relations_le K x l a)

/-- Labelled boxes of a boundary in the convention of StanleySum. -/
abbrev Cells (T : Triple) := Box T.μ T.ν T.lam

/-- A cell of any of the three shapes determines a labelled box. -/
def pack (T : Triple) (s : Fin 3) (c : (T.part s).cells) : Cells T :=
  if h : s = 0 then .inl ⟨c.1, by simpa [Triple.part, h] using c.2⟩
  else if k : s = 1 then .inr (.inl ⟨c.1, by simpa [Triple.part, h, k] using c.2⟩)
  else .inr (.inr ⟨c.1, by simpa [Triple.part, h, k] using c.2⟩)

/-- The row of a labelled box as a unit vector in the common row space. -/
def boxVector (n : ℕ) {T : Triple} : Cells T → Rows K n
  | .inl c => unitRow K n 0 c.1.1
  | .inr (.inl c) => unitRow K n 1 c.1.1
  | .inr (.inr c) => unitRow K n 2 c.1.1

/-- The labels in the arm and leg class (a,l). -/
def boxes (T : Triple) (a l : ℕ) : Finset (Cells T) :=
  Finset.univ.filter fun b => boxAL b = (a,l)

/-- A box of the specified type can only occur on a kept row. -/
theorem kept_of_cell {ρ : YoungDiagram} (c : ρ.cells) (a l : ℕ)
    (h : (ρ.arm c.val, ρ.leg c.val) = (a,l)) :
    ρ.rowLen c.val.1 - ρ.rowLen (c.val.1+l) ≤ a := by
  rcases c with ⟨⟨i,j⟩, hcell⟩
  have hj := mem_iff_lt_rowLen.mp (show (i,j) ∈ ρ from hcell)
  have hi := mem_iff_lt_colLen.mp (show (i,j) ∈ ρ from hcell)
  simp only [Prod.mk.injEq, arm, leg] at h
  have hx : i+l < ρ.colLen j := by omega
  have hy := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hx)
  dsimp
  omega

/-- The vector of each box in the requested class lies in E. -/
theorem boxVector_mem (T : Triple) (n a l : ℕ) (b : Cells T) (hb : b ∈ boxes T a l) :
    boxVector K n (T := T) b ∈ eligible K n T a l := by
  have h := (Finset.mem_filter.mp hb).2
  rcases b with c | c | c
  · exact unitRow_mem K T n a l 0 _ (kept_of_cell (ρ := T.μ) c a l h)
  · exact unitRow_mem K T n a l 1 _ (kept_of_cell (ρ := T.ν) c a l h)
  · exact unitRow_mem K T n a l 2 _ (kept_of_cell (ρ := T.lam) c a l h)

/-- If the two successive drops straddle a, the cell at column dᵢ−a−1
has arm a and leg l. This includes the final nonempty row. -/
theorem exact_row (T : Triple) (n a l : ℕ) (s : Fin 3) (i : ℕ)
    (hb : T.d s i - T.d s (i+l) ≤ a) (hc : a < T.d s i - T.d s (i+l+1)) :
    ∃ b ∈ boxes T a l, boxVector K n (T := T) b = unitRow K n s i := by
  let ρ := T.part s
  let j := ρ.rowLen i - a - 1
  change ρ.rowLen i - ρ.rowLen (i+l) ≤ a at hb
  change a < ρ.rowLen i - ρ.rowLen (i+l+1) at hc
  have hj : j < ρ.rowLen i := by unfold j; omega
  have h₁ := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr
    (show j < ρ.rowLen (i+l) by unfold j; omega))
  have h₂ : ¬i+l+1 < ρ.colLen j := fun he => by
    have hj' := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr he)
    unfold j at hj'
    omega
  let c : ρ.cells := ⟨(i,j), mem_iff_lt_rowLen.mpr hj⟩
  have ha : (ρ.arm c.val, ρ.leg c.val) = (a,l) := by
    simp only [arm, leg, c, Prod.mk.injEq]
    unfold j at *
    omega
  refine ⟨pack T s c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · fin_cases s <;> exact ha
  · fin_cases s <;> rfl

/-- Adjoin the row vectors of a set of boxes to a subspace. -/
def withRows {ι : Type} (H : Submodule K (Rows K n)) (v : ι → Rows K n)
    (S : Finset ι) : Submodule K (Rows K n) :=
  H ⊔ Submodule.span K (v '' (S : Set ι))

/-- Every kept row is congruent modulo H to an exact hook row or to zero. -/
theorem unitRow_span (t : Tree n T) (a l : ℕ) (s : Fin 3) (i : ℕ)
    (hb : T.d s i - T.d s (i+l) ≤ a) :
    unitRow K n s i ∈ withRows K (relations K t a l) (boxVector K n (T := T)) (boxes T a l) := by
  by_cases hi : i < n
  · by_cases hc : T.d s i - T.d s (i+l+1) ≤ a
    · have hb' : T.d s (i+1) - T.d s (i+1+l) ≤ a := by
        have h₀ := T.anti s (show i ≤ i+1 by omega)
        rw [show i+1+l = i+l+1 by omega]
        omega
      have hstep := unitRow_span t a l s (i+1) hb'
      exact (Submodule.sub_mem_iff_left _ hstep).mp
        (Submodule.mem_sup_left (diff_mem K t a l s i hc))
    · obtain ⟨b,hb,he⟩ := exact_row K T n a l s i hb (lt_of_not_ge hc)
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨b,hb,he⟩)
  · rw [unitRow_zero K s (by omega)]
    exact Submodule.zero_mem _
termination_by n-i
decreasing_by omega

/-- For any tree the actual boxes span E modulo H. This is a consequence
of the two matrix rules alone, independent of the tangent comparison. -/
theorem span_boxes (t : Tree n T) (a l : ℕ) :
    withRows K (relations K t a l) (boxVector K n (T := T)) (boxes T a l) =
      eligible K n T a l := by
  apply le_antisymm
  · refine sup_le (relations_le K t a l) (Submodule.span_le.mpr ?_)
    rintro _ ⟨b,hb,rfl⟩
    exact boxVector_mem K T n a l b hb
  · intro u hu
    have hx (i : Row n) : Pi.single i (u i) = u i • unitRow K n i.1 i.2 := by
      ext j
      simp [unitRow, Pi.single_apply]
    rw [← Finset.univ_sum_single u]
    apply Submodule.sum_mem
    intro i _
    rw [hx]
    by_cases hi : Kept T a l i
    · exact Submodule.smul_mem _ _ (unitRow_span K t a l i.1 i.2 hi)
    · rw [hu i hi, zero_smul]
      exact Submodule.zero_mem _

end UnionCorr.StanleySmooth.Honeycomb
end
