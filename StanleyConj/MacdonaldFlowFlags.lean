import StanleyConj.MacdonaldFlowPieri

/-!
# Torus-fixed flags of the skew module and chains of Pieri strips

This module proves two combinatorial statements about the skew module of a pair
ν ⊆ λ of Young diagrams. First, the torus-fixed flags of submodules satisfying
the flag conditions of a word correspond bijectively to the Pieri chains: the
chains from ν to λ that consist of a vertical strip followed by horizontal strips.
These are the chains of the Pieri expansion in `StanleyConj.MacdonaldFlowPieri`,
and `MacdonaldFlow.horizontalFibre` sums over their horizontal part. Second, the
pairs (c, c′) of cells of λ/ν such that the cell above c is in λ/ν and c′ is one
step up and one step right from c are as many as the two-by-two squares in λ/ν.

## Notation

* Cells are pairs (i, j) of a row i and a column j, both numbered from zero, in
  French notation: rows are counted upwards and columns to the right.
* The skew module W := I_ν/I_λ is the quotient of monomial ideals of the plane.
  It has a basis indexed by the cells of λ/ν. Multiplication by x moves a cell
  one step right and multiplication by y moves it one step up. The result is
  zero if the new cell is not in λ/ν.
* A coordinate submodule (`MacdonaldFlow.SkewFlag.Coordinate`) is a set H of
  cells of λ/ν such that every cell of λ/ν weakly above and to the right of a
  cell of H is in H (`MacdonaldFlow.SkewFlag.Stable`). These are the cell sets
  of the submodules of W spanned by cells.
* A stage (`MacdonaldFlow.SkewFlag.Stage`) is a Young diagram ρ with
  ν ⊆ ρ ⊆ λ. Its coordinate submodule is λ/ρ (`MacdonaldFlow.SkewFlag.removed`).
* For a list d = (d_0, …, d_{l−1}) and a number a, a Pieri chain
  (`MacdonaldFlow.SkewFlag.PieriChain`) is a sequence λ = ρ_0 ⊇ ρ_1 ⊇ ⋯ ⊇ ρ_l of
  stages such that ρ_i/ρ_{i+1} is a horizontal strip of size d_i and ρ_l/ν is a
  vertical strip of size a. A fixed flag (`MacdonaldFlow.SkewFlag.FixedFlag`) is
  a sequence ∅ = H_0 ⊆ H_1 ⊆ ⋯ ⊆ H_l of coordinate submodules such that
  |H_{i+1}| = |H_i| + d_i, y maps H_{i+1} into H_i
  (`MacdonaldFlow.SkewFlag.Lowers`), and x acts as zero on W/H_l, which has
  dimension a (`MacdonaldFlow.SkewFlag.Terminal`).

## Main results

* `MacdonaldFlow.SkewFlag.stageEquiv`: if ν ⊆ λ, then ρ ↦ λ/ρ is a bijection from
  stages to coordinate submodules.
* `MacdonaldFlow.SkewFlag.lowers_iff` and `MacdonaldFlow.SkewFlag.terminal_iff`:
  the lowering condition for λ/ρ ⊆ λ/σ with increment d holds if and only if
  ρ/σ is a horizontal strip of size d, and x acts as zero on W/(λ/ρ), of
  dimension a, if and only if ρ/ν is a vertical strip of size a.
* `MacdonaldFlow.SkewFlag.pieriEquivFixedFlag`: if ν ⊆ λ, then ρ_i ↦ λ/ρ_i is a
  bijection from Pieri chains to fixed flags, for every d and a.
* `MacdonaldFlow.SkewFlag.card_betaEntries`: the number of pairs (c, c′) of cells
  of λ/ν such that the cell above c is in λ/ν and c′ is one step up and one step
  right from c equals the number of two-by-two squares in λ/ν.

## Sources

`notes/inprogress/macdonald_flow_polytope/skew_module_flags.md`, §1 (the skew
module), §2, Theorem 1, equation (1) (the flag conditions), §3, Theorem 2 (the
bijection with chains) and §5, "Exactly one generator per square". The note
gives written proofs that the scheme of flags (1) is the critical scheme of the
lattice model, and that the pairs counted by
`MacdonaldFlow.SkewFlag.card_betaEntries` are the frame entries of weight
β = q/t, which give the generators of weight one in the twisted dual frame.
Lean proves only the bijection of finite data and the count, and makes
no statement about the scheme structure.
-/

open Finset YoungDiagram SymFun UnionCorr.Windowing

namespace MacdonaldFlow

namespace SkewFlag

variable {ν lam : YoungDiagram}

/-- A set H of cells of λ/ν is stable if every cell of λ/ν weakly above and to the
right of a cell of H is in H, that is, H is closed under multiplication by x and
y within λ/ν. -/
def Stable (ν lam : YoungDiagram) (H : Finset (ℕ × ℕ)) : Prop :=
  H ⊆ skew ν lam ∧ ∀ a ∈ H, ∀ b ∈ skew ν lam, a ≤ b → b ∈ H

/-- The coordinate submodules of the skew module W = I_ν/I_λ: the stable sets of
cells of λ/ν. -/
abbrev Coordinate (ν lam : YoungDiagram) :=
  {H : Finset (ℕ × ℕ) // Stable ν lam H}

/-- A stage: a Young diagram ρ with ν ⊆ ρ ⊆ λ. -/
abbrev Stage (ν lam : YoungDiagram) :=
  {ρ : YoungDiagram // ν ≤ ρ ∧ ρ ≤ lam}

/-- The coordinate submodule λ/ρ of a stage ρ. -/
def removed (ρ : Stage ν lam) : Coordinate ν lam :=
  ⟨skew ρ.val lam, by
    constructor
    · intro a ha
      obtain ⟨h,h'⟩ := mem_skew.mp ha
      exact mem_skew.mpr ⟨h, fun hv => h' (ρ.property.1 hv)⟩
    · intro a ha b hb hab
      exact mem_skew.mpr ⟨(mem_skew.mp hb).1, fun h =>
        (mem_skew.mp ha).2 (ρ.val.isLowerSet hab h)⟩⟩

/-- For ν ⊆ λ, the stage obtained from a coordinate submodule H by deleting the
cells of H from λ. -/
def remaining (h : ν ≤ lam) (H : Coordinate ν lam) : Stage ν lam :=
  ⟨⟨lam.cells \ H.val, by
    intro b a hab hb
    obtain ⟨hbl,hbH⟩ := mem_sdiff.mp hb
    refine mem_sdiff.mpr ⟨lam.isLowerSet hab hbl, fun ha => hbH ?_⟩
    have hn := (mem_skew.mp (H.property.1 ha)).2
    exact H.property.2 a ha b (mem_skew.mpr ⟨hbl, fun hv => hn (ν.isLowerSet hab hv)⟩) hab⟩,
   fun _ ha => mem_sdiff.mpr ⟨h ha, fun hh => (mem_skew.mp (H.property.1 hh)).2 ha⟩,
   fun _ ha => (mem_sdiff.mp ha).1⟩

/-- If ν ⊆ λ, then ρ ↦ λ/ρ is a bijection from stages to coordinate submodules,
with inverse H ↦ λ minus H. -/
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

/-- The lowering condition for coordinate submodules H and K with increment d:
H ⊆ K, |K| = |H| + d, and multiplication by y maps K into H. -/
def Lowers (H K : Coordinate ν lam) (d : ℕ) : Prop :=
  H.val ⊆ K.val ∧ K.val.card = H.val.card + d ∧
  ∀ i j, (i,j) ∈ K.val → (i+1,j) ∈ lam → (i+1,j) ∈ H.val

/-- The terminal condition for a coordinate submodule H and a number a: the
quotient W/H has dimension a, and multiplication by x maps W into H. -/
def Terminal (H : Coordinate ν lam) (a : ℕ) : Prop :=
  H.val.card + a = (skew ν lam).card ∧
  ∀ i j, (i,j) ∈ skew ν lam → (i,j+1) ∈ lam → (i,j+1) ∈ H.val

/-- For every stage ρ, |λ/ρ| + |ρ| = |λ|. -/
theorem removed_card (ρ : Stage ν lam) :
    (removed ρ).val.card + ρ.val.size = lam.size := by
  exact card_sdiff_add_card_eq_card (cells_subset_iff.mpr ρ.property.2)

/-- For stages ρ and σ, the lowering condition for λ/ρ and λ/σ with increment d
holds if and only if ρ/σ is a horizontal strip of size d. -/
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

/-- For a stage ρ, the terminal condition for λ/ρ and a holds if and only if ρ/ν is
a vertical strip of size a. -/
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

/-- The Pieri chains for d = (d_0, …, d_{l−1}) and a: sequences of stages
λ = ρ_0, ρ_1, …, ρ_l such that ρ_i/ρ_{i+1} is a horizontal strip of size d_i and
ρ_l/ν is a vertical strip of size a. The chain is read from λ down to ν. -/
def PieriChain (ν lam : YoungDiagram) (d : Fin l → ℕ) (a : ℕ) :=
  {ρ : Fin (l+1) → Stage ν lam //
    (ρ 0).val = lam ∧
    (∀ i : Fin l, (ρ i.castSucc).val ∈ hStrips (ρ i.succ).val (d i)) ∧
    (ρ (Fin.last l)).val ∈ vStrips ν a}

/-- The fixed flags for d and a: sequences of coordinate submodules
∅ = H_0, H_1, …, H_l such that H_i and H_{i+1} satisfy the lowering condition with
increment d_i and H_l satisfies the terminal condition for a. -/
def FixedFlag (ν lam : YoungDiagram) (d : Fin l → ℕ) (a : ℕ) :=
  {H : Fin (l+1) → Coordinate ν lam //
    (H 0).val = ∅ ∧
    (∀ i : Fin l, Lowers (H i.castSucc) (H i.succ) (d i)) ∧
    Terminal (H (Fin.last l)) a}

/-- For a stage ρ, λ/ρ is empty if and only if ρ = λ. -/
theorem removed_empty_iff (ρ : Stage ν lam) :
    (removed ρ).val = ∅ ↔ ρ.val = lam := by
  change lam.cells \ ρ.val.cells = ∅ ↔ _
  rw [sdiff_eq_empty_iff_subset, cells_subset_iff]
  exact ⟨fun h => le_antisymm ρ.property.2 h, fun h => h.ge⟩

/-- If ν ⊆ λ, then ρ_i ↦ λ/ρ_i is a bijection from the Pieri chains for d and a to
the fixed flags for d and a. This holds for all d and a, including a = 0 and the
empty list d. It is a bijection of finite sets and says nothing about the scheme
structure of the flag scheme. -/
def pieriEquivFixedFlag (h : ν ≤ lam) (d : Fin l → ℕ) (a : ℕ) :
    PieriChain ν lam d a ≃ FixedFlag ν lam d a := by
  unfold PieriChain FixedFlag
  refine Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) (stageEquiv h)) ?_
  intro ρ
  change _ ↔ (removed (ρ 0)).val = ∅ ∧
    (∀ i : Fin l, Lowers (removed (ρ i.castSucc)) (removed (ρ i.succ)) (d i)) ∧
    Terminal (removed (ρ (Fin.last l))) a
  simp only [removed_empty_iff, lowers_iff, terminal_iff]

/-- The two-by-two squares in λ/ν, each recorded by its bottom left cell (i, j): the
cells (i, j) of λ/ν such that (i + 1, j), (i, j + 1) and (i + 1, j + 1) are also
in λ/ν. -/
def squares (ν lam : YoungDiagram) : Finset (ℕ × ℕ) :=
  (skew ν lam).filter fun a => (a.1+1,a.2) ∈ skew ν lam ∧
    (a.1,a.2+1) ∈ skew ν lam ∧ (a.1+1,a.2+1) ∈ skew ν lam

/-- The pairs (c, c′) of cells of λ/ν such that the cell above c is in λ/ν and c′ is
one step up and one step right from c. In the frame of
`notes/inprogress/macdonald_flow_polytope/skew_module_flags.md`, §5, these are
the entries of weight β = q/t, since an entry from c to c′ has the weight of c′
divided by that of c. -/
def betaEntries (ν lam : YoungDiagram) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((skew ν lam) ×ˢ (skew ν lam)).filter fun p =>
    (p.1.1+1,p.1.2) ∈ skew ν lam ∧ p.2 = (p.1.1+1,p.1.2+1)

/-- The number of pairs in `MacdonaldFlow.SkewFlag.betaEntries` equals the number
of two-by-two squares in λ/ν. The map (c, c′) ↦ c is a bijection: the cell to the
right of c is in λ/ν because λ and ν are Young diagrams. In the
note `skew_module_flags.md`, §5, this count is the number of generators of
weight one in the twisted dual frame. -/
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
