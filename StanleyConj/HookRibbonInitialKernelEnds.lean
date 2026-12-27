import StanleyConj.HookRibbonInitialColumnSpan
import StanleyConj.HookRibbonInitialRankMark

/-!
# Minimal endpoints for the outgoing kernel

Codex, `bdd_circular_facets.md` §§3–4, (2) and the basis following (4),
at 52e4bc7 (unpublished). An unselected column i has a first index J i
where a relation can end. These indices are independent of the point at
exact ranks and pairwise distinct.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix

variable {p : ℕ} {S : Finset (LSite p)} {pos t : Bool} {x : NCoord p → ℂ}
  {A : Matrix (Fin p) (Fin p) ℂ} {i j : Fin p} {u : ℕ} {v w : Fin p → ℂ}

/-- A relation valid on one interval remains valid on a longer one. -/
theorem KernelColumn.extend (hv : KernelColumn A i u v) {m : ℕ} (hu : u ≤ m) :
    KernelColumn A i m v :=
  ⟨hv.first,fun j hj => ⟨(hv.bounds j hj).1,(hv.bounds j hj).2.trans hu⟩,hv.relation⟩

/-- A relation must include its normalized first column. -/
theorem KernelColumn.le (hv : KernelColumn A i u v) : i.val ≤ u :=
  (hv.bounds i (by rw [hv.first]; exact one_ne_zero)).2

/-- Full suffix dependence is exactly absence from the marked columns. -/
theorem kernelColumn_suffix (hx : x ∈ lineExact pos S) (t : Bool) (i : Fin p) :
    (∃ v, KernelColumn (localBlocks pos x t) i (p-1) v) ↔ i ∉ markedColumns S t := by
  rw [lineExact_kernelColumn_iff hx t i (by omega)]
  have he : (S.filter fun e => e.src.val ≤ p-1) = S :=
    filter_true_of_mem fun e _ => by omega
  simp only [rectLength,Bool.false_eq_true,↓reduceIte,he,markedColumns,mem_filter,
    mem_univ,true_and,Tours.marked_iff_drop S t i.isLt]
  have := Tours.chainLen_step S t i.val
  omega

/-- The pairing data D of (2), represented by the end index J i at
each unselected position. Values at marks are immaterial. -/
structure KernelEnds (S : Finset (LSite p)) (t : Bool) (J : Fin p → Fin p) : Prop where
  /-- An interval cannot end before its start. -/
  le : ∀ i, i ≤ J i
  /-- The eligible ends are detected by equal adjacent interval ranks. -/
  drop : ∀ i u, i.val ≤ u →
    (i ∉ markedColumns S t ∧ (J i).val ≤ u ↔
      rectLength S t false i.val u = rectLength S t false (i.val+1) u)

/-- The first dependence endpoint exists on every nonempty exact
rank locus. It is specified purely by chain lengths. -/
theorem kernelEnds_exist (hx : x ∈ lineExact pos S) (t : Bool) :
    ∃ J, KernelEnds S t J := by
  classical
  let A := localBlocks pos x t
  let dep (i : Fin p) (u : ℕ) := ∃ v, KernelColumn A i u v
  have hJ (i : Fin p) : ∃ j : Fin p, i ≤ j ∧
      ∀ u, (i ∉ markedColumns S t ∧ j.val ≤ u ↔ dep i u) := by
    have hs : dep i (p-1) ↔ i ∉ markedColumns S t := kernelColumn_suffix hx t i
    have hm (u) : dep i u → i ∉ markedColumns S t := by
      rintro ⟨v,hv⟩
      exact hs.mp ⟨v,hv.first,fun k hk => ⟨(hv.bounds k hk).1,by omega⟩,hv.relation⟩
    by_cases hi : i ∈ markedColumns S t
    · exact ⟨i,le_rfl,fun u => ⟨fun h => (h.1 hi).elim,fun h => (hm u h hi).elim⟩⟩
    have hex : ∃ u, dep i u := ⟨_,hs.mpr hi⟩
    have hp := i.isLt
    have hb := Nat.find_min' hex (hs.mpr hi)
    obtain ⟨v,hv⟩ := Nat.find_spec hex
    exact ⟨⟨Nat.find hex,by omega⟩,hv.le,fun _ =>
      ⟨fun h => ⟨v,hv.extend h.2⟩,fun h => ⟨hi,Nat.find_min' hex h⟩⟩⟩
  choose J hle hdep using hJ
  exact ⟨J,hle,fun i u hu => (hdep i u).trans (lineExact_kernelColumn_iff hx t i hu)⟩

variable {J : Fin p → Fin p}

/-- The same endpoints work at every other point of the exact locus. -/
theorem KernelEnds.relation_iff (hJ : KernelEnds S t J) (hx : x ∈ lineExact pos S)
    (i : Fin p) (u : ℕ) :
    (∃ v, KernelColumn (localBlocks pos x t) i u v) ↔
      i ∉ markedColumns S t ∧ (J i).val ≤ u := by
  by_cases hi : i.val ≤ u
  · rw [lineExact_kernelColumn_iff hx t i hi,← hJ.drop i u hi]
  · exact ⟨fun ⟨_,h⟩ => (hi h.le).elim,fun h => (hi (Nat.le_trans (hJ.le i) h.2)).elim⟩

/-- A normalized relation at the first possible end has nonzero
last coefficient. -/
theorem KernelEnds.last_ne (hJ : KernelEnds S t J) (hx : x ∈ lineExact pos S)
    (hv : KernelColumn (localBlocks pos x t) i (J i).val v) : v (J i) ≠ 0 := by
  intro he
  have hi : i ≠ J i := fun hh => one_ne_zero (hv.first.symm.trans ((congrArg v hh).trans he))
  have hl := (hJ.le i).lt_of_ne hi
  have hh : KernelColumn (localBlocks pos x t) i ((J i).val-1) v := by
    refine ⟨hv.first,fun j hj => ?_,hv.relation⟩
    have hne : j ≠ J i := fun h => hj (h.symm ▸ he)
    have := hv.bounds j hj
    omega
  have := ((hJ.relation_iff hx i _).mp ⟨_,hh⟩).2
  omega

/-- Two different starts cannot share a minimal end. Otherwise a
linear combination cancels that end without changing the earlier
first coefficient. -/
theorem KernelEnds.separate (hJ : KernelEnds S t J) (hx : x ∈ lineExact pos S)
    (hi : i ∉ markedColumns S t) (hj : j ∉ markedColumns S t) (hij : i < j) : J i ≠ J j := by
  intro h
  obtain ⟨v,hv⟩ := (hJ.relation_iff hx i _).mpr ⟨hi,le_refl _⟩
  obtain ⟨w,hw⟩ := (hJ.relation_iff hx j _).mpr ⟨hj,le_refl _⟩
  have hn := hJ.last_ne hx hw
  rw [← h] at hn
  let c := v (J i) / w (J i)
  let u (k : Fin p) := v k - c * w k
  have hu : KernelColumn (localBlocks pos x t) i (J i).val u := by
    constructor
    · have he : w i = 0 := of_not_not fun h' => hij.not_ge (hw.bounds i h').1
      simp [u,hv.first,he]
    · intro k hk
      by_cases h0 : v k = 0
      · have hn' : w k ≠ 0 := fun hh => hk (by simp [u,h0,hh])
        rw [h]
        exact ⟨hij.le.trans (hw.bounds _ hn').1,(hw.bounds _ hn').2⟩
      · exact hv.bounds k h0
    · simp only [u,sub_smul,mul_smul,sum_sub_distrib,← Finset.smul_sum,
        hv.relation,hw.relation,smul_zero,sub_zero]
  exact hJ.last_ne hx hu (by simp [u,c,div_mul_cancel₀ _ hn])

end SymFun.HookRibbon.Circular
