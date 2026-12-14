import StanleyConj.MacdonaldFlowPieri

/-!
# Fixed flags in the skew module and the Pieri terms of a flow word

The basis of the skew module is indexed by cells in French notation.
Multiplication by x moves right and multiplication by y moves up.
A coordinate submodule is closed under all monomial multiples in the
skew diagram. Its complement in the outer shape is a Young diagram.

We prove the combinatorial equivalence of these flags and the strips
used by `MacdonaldFlow.horizontalFibre`, read from the output back to
the input. We also identify the frame entries of weight qu with
two-by-two squares. The scheme and complex comparisons are written
arguments in `notes/inprogress/flow-geometry/correspondence.md`,
§§2–5, 13 December 2026.
-/

open Finset YoungDiagram SymFun UnionCorr.Windowing

namespace MacdonaldFlow

namespace SkewFlag

variable {ν lam : YoungDiagram}

/-- A subset of skew basis cells closed under all monomial multiples
that are still in the skew diagram. -/
def Stable (ν lam : YoungDiagram) (H : Finset (ℕ × ℕ)) : Prop :=
  H ⊆ skew ν lam ∧ ∀ a ∈ H, ∀ b ∈ skew ν lam, a ≤ b → b ∈ H

/-- The coordinate submodules of the skew module. -/
abbrev Coordinate (ν lam : YoungDiagram) :=
  {H : Finset (ℕ × ℕ) // Stable ν lam H}

/-- A physical diagram between the input and output. -/
abbrev Stage (ν lam : YoungDiagram) :=
  {ρ : YoungDiagram // ν ≤ ρ ∧ ρ ≤ lam}

/-- Removing an intermediate diagram gives a coordinate submodule. -/
def removed (ρ : Stage ν lam) : Coordinate ν lam :=
  ⟨skew ρ.val lam, by
    constructor
    · intro a ha
      obtain ⟨h,h'⟩ := mem_skew.mp ha
      exact mem_skew.mpr ⟨h, fun hv => h' (ρ.property.1 hv)⟩
    · intro a ha b hb hab
      exact mem_skew.mpr ⟨(mem_skew.mp hb).1, fun h =>
        (mem_skew.mp ha).2 (ρ.val.isLowerSet hab h)⟩⟩

/-- Complementation in the output takes a coordinate submodule back
to an intermediate Young diagram. -/
def remaining (h : ν ≤ lam) (H : Coordinate ν lam) : Stage ν lam :=
  ⟨⟨lam.cells \ H.val, by
    intro b a hab hb
    obtain ⟨hbl,hbH⟩ := mem_sdiff.mp hb
    refine mem_sdiff.mpr ⟨lam.isLowerSet hab hbl, fun ha => hbH ?_⟩
    have hn := (mem_skew.mp (H.property.1 ha)).2
    exact H.property.2 a ha b (mem_skew.mpr ⟨hbl, fun hv => hn (ν.isLowerSet hab hv)⟩) hab⟩,
   fun _ ha => mem_sdiff.mpr ⟨h ha, fun hh => (mem_skew.mp (H.property.1 hh)).2 ha⟩,
   fun _ ha => (mem_sdiff.mp ha).1⟩

/-- Coordinate submodules correspond bijectively to intermediate diagrams. -/
def stageEquiv (h : ν ≤ lam) : Stage ν lam ≃ Coordinate ν lam where
  toFun := removed
  invFun := remaining h
  left_inv ρ := by
    apply Subtype.ext
    apply YoungDiagram.ext
    ext a
    change a ∈ lam.cells \ skew ρ.val lam ↔ _
    rw [mem_sdiff, mem_skew]
    simp only [mem_cells]
    exact ⟨fun ⟨hl,hn⟩ => by_contra fun hp => hn ⟨hl,hp⟩,
      fun hp => ⟨ρ.property.2 hp, fun k => k.2 hp⟩⟩
  right_inv H := by
    apply Subtype.ext
    ext a
    change a ∈ skew (remaining h H).val lam ↔ a ∈ H.val
    rw [mem_skew]
    change a ∈ lam ∧ a ∉ lam.cells \ H.val ↔ _
    rw [mem_sdiff, mem_cells]
    exact ⟨fun ⟨hl,hn⟩ => by_contra fun hp => hn ⟨hl,hp⟩,
      fun hp => ⟨(mem_skew.mp (H.property.1 hp)).1, fun k => k.2 hp⟩⟩

/-- One horizontal removal increases the submodule by d dimensions
and y maps the larger submodule into the smaller one. -/
def Lowers (H K : Coordinate ν lam) (d : ℕ) : Prop :=
  H.val ⊆ K.val ∧ K.val.card = H.val.card + d ∧
  ∀ i j, (i,j) ∈ K.val → (i+1,j) ∈ lam → (i+1,j) ∈ H.val

/-- In the final quotient of dimension a, multiplication by x is zero. -/
def Terminal (H : Coordinate ν lam) (a : ℕ) : Prop :=
  H.val.card + a = (skew ν lam).card ∧
  ∀ i j, (i,j) ∈ skew ν lam → (i,j+1) ∈ lam → (i,j+1) ∈ H.val

/-- The dimensions of the removed part and its complement add to the
size of the output. -/
theorem removed_card (ρ : Stage ν lam) :
    (removed ρ).val.card + ρ.val.size = lam.size := by
  exact card_sdiff_add_card_eq_card (cells_subset_iff.mpr ρ.property.2)

/-- The lowering condition on a pair of coordinate submodules is
exactly horizontal Pieri in reverse order, including the strip size. -/
theorem lowers_iff (ρ σ : Stage ν lam) (d : ℕ) :
    Lowers (removed ρ) (removed σ) d ↔ ρ.val ∈ hStrips σ.val d := by
  classical
  have hr := removed_card ρ
  have hs := removed_card σ
  rw [hStrips, mem_filter, PairForm.mem_partitionsOf]
  change _ ↔ ρ.val.size = σ.val.size + d ∧ _
  constructor
  · rintro ⟨hsub,hcard,hy⟩
    refine ⟨by omega, ?_, ?_⟩
    · intro a ha
      by_contra h
      exact (mem_skew.mp (hsub (mem_skew.mpr ⟨σ.property.2 ha,h⟩))).2 ha
    · intro i
      by_contra! h
      have hp : (i+1,σ.val.rowLen i) ∈ ρ.val := mem_iff_lt_rowLen.mpr h
      have hl := ρ.property.2 hp
      have hh : (i,σ.val.rowLen i) ∈ (removed σ).val :=
        mem_skew.mpr ⟨lam.up_left_mem (Nat.le_succ _) le_rfl hl, by simp [mem_iff_lt_rowLen]⟩
      exact (mem_skew.mp (hy _ _ hh hl)).2 hp
  · rintro ⟨hc,hsub,hstrip⟩
    refine ⟨?_, by omega, ?_⟩
    · intro a ha
      obtain ⟨hl,hp⟩ := mem_skew.mp ha
      exact mem_skew.mpr ⟨hl,fun h => hp (hsub h)⟩
    · intro i j hij hl
      exact mem_skew.mpr ⟨hl, fun hp => (mem_skew.mp hij).2
        (mem_iff_lt_rowLen.mpr ((mem_iff_lt_rowLen.mp hp).trans_le (hstrip i)))⟩

/-- The last quotient is killed by x exactly when its cells form the
initial vertical Pieri strip, with its dimension equal to the strip size. -/
theorem terminal_iff (ρ : Stage ν lam) (a : ℕ) :
    Terminal (removed ρ) a ↔ ρ.val ∈ vStrips ν a := by
  classical
  have hr := removed_card ρ
  have hn : (skew ν lam).card + ν.size = lam.size :=
    card_sdiff_add_card_eq_card (cells_subset_iff.mpr (ρ.property.1.trans ρ.property.2))
  rw [vStrips, mem_filter, PairForm.mem_partitionsOf]
  change _ ↔ ρ.val.size = ν.size + a ∧ _
  constructor
  · rintro ⟨hcard,hx⟩
    refine ⟨by omega,ρ.property.1,fun i => ?_⟩
    by_contra! h
    have hp : (i,ν.rowLen i + 1) ∈ ρ.val := mem_iff_lt_rowLen.mpr h
    have hl := ρ.property.2 hp
    have hh : (i,ν.rowLen i) ∈ skew ν lam :=
      mem_skew.mpr ⟨lam.up_left_mem le_rfl (Nat.le_succ _) hl, by simp [mem_iff_lt_rowLen]⟩
    exact (mem_skew.mp (hx _ _ hh hl)).2 hp
  · rintro ⟨hc,_,hstrip⟩
    refine ⟨by omega, ?_⟩
    intro i j h hl
    refine mem_skew.mpr ⟨hl, fun hp => (mem_skew.mp h).2 ?_⟩
    have hj := (mem_iff_lt_rowLen.mp hp).trans_le (hstrip i)
    exact mem_iff_lt_rowLen.mpr (by omega)

variable {l : ℕ}

/-- Intermediate diagrams read from the output down to the partition
after the vertical step. The vertical strip has size a. -/
def PieriChain (ν lam : YoungDiagram) (d : Fin l → ℕ) (a : ℕ) :=
  {ρ : Fin (l+1) → Stage ν lam //
    (ρ 0).val = lam ∧
    (∀ i : Fin l, (ρ i.castSucc).val ∈ hStrips (ρ i.succ).val (d i)) ∧
    (ρ (Fin.last l)).val ∈ vStrips ν a}

/-- The coordinate flags start with zero, increase by d at successive
steps lowered by y and leave a quotient of dimension a killed by x. -/
def FixedFlag (ν lam : YoungDiagram) (d : Fin l → ℕ) (a : ℕ) :=
  {H : Fin (l+1) → Coordinate ν lam //
    (H 0).val = ∅ ∧
    (∀ i : Fin l, Lowers (H i.castSucc) (H i.succ) (d i)) ∧
    Terminal (H (Fin.last l)) a}

/-- The initial zero submodule corresponds to the output diagram. -/
theorem removed_empty_iff (ρ : Stage ν lam) :
    (removed ρ).val = ∅ ↔ ρ.val = lam := by
  change lam.cells \ ρ.val.cells = ∅ ↔ _
  rw [sdiff_eq_empty_iff_subset, cells_subset_iff]
  exact ⟨fun h => le_antisymm ρ.property.2 h, fun h => h.ge⟩

/-- Complementation in the output at every stage identifies the Pieri
chains with the fixed flags. This includes the full word (a = 0) and
the empty horizontal word. It is an equivalence of finite combinatorial
data, without any assertion of reducedness of the flag scheme. -/
def pieriEquivFixedFlag (h : ν ≤ lam) (d : Fin l → ℕ) (a : ℕ) :
    PieriChain ν lam d a ≃ FixedFlag ν lam d a := by
  unfold PieriChain FixedFlag
  refine Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) (stageEquiv h)) ?_
  intro ρ
  change _ ↔ (removed (ρ 0)).val = ∅ ∧
    (∀ i : Fin l, Lowers (removed (ρ i.castSucc)) (removed (ρ i.succ)) (d i)) ∧
    Terminal (removed (ρ (Fin.last l))) a
  simp only [removed_empty_iff, lowers_iff, terminal_iff]

/-- A square is recorded by its bottom left cell in French notation. -/
def squares (ν lam : YoungDiagram) : Finset (ℕ × ℕ) :=
  (skew ν lam).filter fun a => (a.1+1,a.2) ∈ skew ν lam ∧
    (a.1,a.2+1) ∈ skew ν lam ∧ (a.1+1,a.2+1) ∈ skew ν lam

/-- The frame coordinates send a cell with a cell above it to any
cell. The monomial weight of such an entry in the dual skew basis is
the weight of the target cell divided by that of the source cell.
The weight is qu exactly for displacement (1,1). -/
def betaEntries (ν lam : YoungDiagram) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((skew ν lam) ×ˢ (skew ν lam)).filter fun p =>
    (p.1.1+1,p.1.2) ∈ skew ν lam ∧ p.2 = (p.1.1+1,p.1.2+1)

/-- There is exactly one trivial exterior weight in the twisted dual
frame per square. The fourth corner belongs by the two lower set
conditions defining a skew shape. -/
theorem card_betaEntries (ν lam : YoungDiagram) :
    (betaEntries ν lam).card = (squares ν lam).card := by
  apply card_bij (fun p _ => p.1)
  · rintro ⟨⟨i,j⟩,b⟩ hp
    obtain ⟨hm,hup,hb⟩ := mem_filter.mp hp
    obtain ⟨ha,hd⟩ := mem_product.mp hm
    change b = (i+1,j+1) at hb
    subst b
    refine mem_filter.mpr ⟨ha, hup, mem_skew.mpr ⟨?_, ?_⟩, hd⟩
    · exact lam.up_left_mem (Nat.le_succ i) le_rfl (mem_skew.mp hd).1
    · exact fun h => (mem_skew.mp ha).2 (ν.up_left_mem le_rfl (Nat.le_succ j) h)
  · intro p hp q hq he
    have h1 := (mem_filter.mp hp).2.2
    have h2 := (mem_filter.mp hq).2.2
    change p.1 = q.1 at he
    exact Prod.ext he (by rw [h1, h2, he])
  · intro a ha
    obtain ⟨h,hup,_,hd⟩ := mem_filter.mp ha
    exact ⟨(a,(a.1+1,a.2+1)), mem_filter.mpr ⟨mem_product.mpr ⟨h,hd⟩,hup,rfl⟩, rfl⟩

end SkewFlag
end MacdonaldFlow
