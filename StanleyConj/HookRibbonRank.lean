import StanleyConj.HookRibbonBlockMaps
import StanleyConj.HookRibbonModel
import StanleyConj.GeoProduct

/-!
# The rank reduction at the skew point of a hook

For a skew shape `λ/ν` with no `2 × 2` square, `e_h` horizontal edges and `e_v` vertical edges,
and for `a, b` with `r = a + e_h`, `l = b + e_v`, this file proves `RankReduction` of
`HookRibbonModel`: the tangent cone of `Y_{r,l} × ℂ^γ` at the point `(yPoint ι, 0)` of the
matrices of `x` and `y` on the boxes of `λ/ν` is, by a linear substitution of the coordinates
that is homogeneous for the weights of the plane torus and the total degree, the tangent cone of
`Y_{a,b}` at `0` times an affine space (`rankReduction_holds`).

The statement is Codex, `bdd_hook_germ.md`, §4, for the tangent cone at the point of §5
(`52e4bc7`, 13 December 2026; unpublished and ours). The comparison of the tangent cones is
`BasePt.tc_comap` (`HookRibbonBlockMaps`). This file supplies

* the weights of the substitution `psi` (`psiV_weighted`), for abstract weights of the row and
  column indices;
* the two orderings of the boxes of `λ/ν` in three blocks (`rowE`, `colE`): the boxes with a
  left neighbour, with an upper neighbour, and the rest (`TargetEnd`) for the rows of `A`; the
  boxes with a right neighbour, with a lower neighbour, and the rest (`SourceEnd`) for its
  columns. The two first classes are disjoint because `λ/ν` has no square;
* the base point: in these blocks the matrix of `x` is `diag(1, 0, 0)` and the matrix of `y` is
  `diag(0, 1, 0)` (`basePt_yPoint`);
* the block data `rankBlockData` with the weights of the free coordinates, and the identity
  `∑_{SourceEnd} deg - ∑_{TargetEnd} deg = e_h ε₁ - e_v ε₂` behind the weights of `U` and `V`.
-/

open Matrix MvPolynomial Geo

noncomputable section

namespace SymFun.HookRibbon

open UnionCorr StairTC Window WGA.Onto

/-! ## The weights of the linear substitution -/

section Weights

variable {M : Type*} [AddCommGroup M] {a b m₁ m₂ : ℕ} (γ : Type*)
  (eR eC : Fin (a + m₁ + (b + m₂) + 1) ≃ Blk m₁ m₂ (a + b + 1))
  (dx dy wU wV : M) (cR cC : Blk m₁ m₂ (a + b + 1) → M) (wγ : γ → M)

/-- Weights of the coordinates of `Y_{a+m₁, b+m₂} × ℂ^γ` from weights `cR`, `cC` of the row and
column indices in blocks: `A_ij ↦ dx + cC_j - cR_i`, `B_ji ↦ dy + cR_i - cC_j`. -/
def srcWt : SrcV a b m₁ m₂ γ → M
  | .inl (.A i j) => dx + cC (eC j) - cR (eR i)
  | .inl (.B j i) => dy + cR (eR i) - cC (eC j)
  | .inl .U => wU
  | .inl .V => wV
  | .inr g => wγ g

/-- The weights of the free coordinates: those of the entries of `A` and `B` they replace. -/
def freeWt : FreeIdx m₁ m₂ (a + b + 1) → M
  | .inl (.inl (i, j)) => dx + cC (.inl j) - cR (.inl i)
  | .inl (.inr (.inl (i, y))) => dx + cC (.inr y) - cR (.inl i)
  | .inl (.inr (.inr (x, j))) => dx + cC (.inl j) - cR (.inr x)
  | .inr (.inl (i, j)) => dy + cR (.inr (.inl j)) - cC (.inr (.inl i))
  | .inr (.inr (.inl (i, n))) => dy + cR (.inr (.inr n)) - cC (.inr (.inl i))
  | .inr (.inr (.inr (n, j))) => dy + cR (.inr (.inl j)) - cC (.inr (.inr n))

/-- Weights of the coordinates of `Y_{a,b} × ℂ^γ × ℂ^d`: the weights of the last blocks on
`Y_{a,b}`, and `freeWt` on the free coordinates. -/
def tgtWt : TgtV a b m₁ m₂ γ → M
  | .inl (.A n n') => dx + cC (.inr (.inr n')) - cR (.inr (.inr n))
  | .inl (.B n n') => dy + cR (.inr (.inr n')) - cC (.inr (.inr n))
  | .inl .U => wU
  | .inl .V => wV
  | .inr (.inl g) => wγ g
  | .inr (.inr f) => freeWt dx dy cR cC f

theorem srcWt_A (i j : Fin (a + m₁ + (b + m₂) + 1)) :
    srcWt γ eR eC dx dy wU wV cR cC wγ (.inl (.A i j)) = dx + cC (eC j) - cR (eR i) := rfl

theorem srcWt_B (j i : Fin (a + m₁ + (b + m₂) + 1)) :
    srcWt γ eR eC dx dy wU wV cR cC wγ (.inl (.B j i)) = dy + cR (eR i) - cC (eC j) := rfl

variable {dx dy cR cC}

/-- `psi` is homogeneous for the weights `srcWt` and `tgtWt`, when the row index `i` of the
first block has the weight `dx + cC_i` and the column index `j` of the second block has the
weight `dy + cR_j`. These are the relations at a base point `A = diag(1, 0, 0)`,
`B = diag(0, 1, 0)`. They are used for the entries `B₁₂ ↦ -A₁₂` and `B₂₁ ↦ -A₂₁`. -/
theorem psiV_weighted (h1 : ∀ i, cR (.inl i) = dx + cC (.inl i))
    (h2 : ∀ j, cC (.inr (.inl j)) = dy + cR (.inr (.inl j))) (v : SrcV a b m₁ m₂ γ) :
    IsWeightedHomogeneous (tgtWt γ dx dy wU wV cR cC wγ) (psiV γ eR eC v)
      (srcWt γ eR eC dx dy wU wV cR cC wγ v) := by
  rcases v with (⟨i, j⟩ | ⟨j, i⟩ | _ | _) | g
  · rw [psiV_A, srcWt_A]
    generalize eR i = x
    generalize eC j = y
    rcases x with i' | i' | n
    · rcases y with j' | y'
      · exact isWeightedHomogeneous_X _ _ _
      · exact isWeightedHomogeneous_X _ _ _
    · rcases y with j' | j' | n'
      · exact isWeightedHomogeneous_X _ _ _
      · exact isWeightedHomogeneous_zero _ _ _
      · exact isWeightedHomogeneous_zero _ _ _
    · rcases y with j' | j' | n'
      · exact isWeightedHomogeneous_X _ _ _
      · exact isWeightedHomogeneous_zero _ _ _
      · exact isWeightedHomogeneous_X _ _ _
  · rw [psiV_B, srcWt_B]
    generalize eC j = x
    generalize eR i = y
    rcases x with i' | i' | n
    · rcases y with j' | j' | n'
      · exact isWeightedHomogeneous_zero _ _ _
      · have e : dy + cR (.inr (.inl j')) - cC (.inl i') =
            dx + cC (.inr (.inl j')) - cR (.inl i') := by
          rw [h1, h2]
          abel
        rw [psiB_12_inl, e]
        exact (isWeightedHomogeneous_X _ _ _).neg
      · rw [psiB_12_inr]
        exact isWeightedHomogeneous_zero _ _ _
    · rcases y with j' | j' | n'
      · have e : dy + cR (.inl j') - cC (.inr (.inl i')) =
            dx + cC (.inl j') - cR (.inr (.inl i')) := by
          rw [h1, h2]
          abel
        rw [psiB_21_inl, e]
        exact (isWeightedHomogeneous_X _ _ _).neg
      · exact isWeightedHomogeneous_X _ _ _
      · exact isWeightedHomogeneous_X _ _ _
    · rcases y with j' | j' | n'
      · rw [psiB_21_inr]
        exact isWeightedHomogeneous_zero _ _ _
      · exact isWeightedHomogeneous_X _ _ _
      · exact isWeightedHomogeneous_X _ _ _
  · have h := (isWeightedHomogeneous_C (tgtWt γ dx dy wU wV cR cC wγ) (sgn eR eC)).mul
      (isWeightedHomogeneous_X (R := ℂ) (tgtWt γ dx dy wU wV cR cC wγ) (Sum.inl YCoord.U))
    rw [zero_add] at h
    exact h
  · have h := (isWeightedHomogeneous_C (tgtWt γ dx dy wU wV cR cC wγ) (sgn eR eC)).mul
      (isWeightedHomogeneous_X (R := ℂ) (tgtWt γ dx dy wU wV cR cC wγ) (Sum.inl YCoord.V))
    rw [zero_add] at h
    exact h
  · exact isWeightedHomogeneous_X _ _ _

/-- The sums of the weights of the last blocks of the columns and of the rows differ by
`m₁ dx - m₂ dy`, when the weights of all rows and of all columns have the same sum. -/
theorem sum_ends (h1 : ∀ i, cR (.inl i) = dx + cC (.inl i))
    (h2 : ∀ j, cC (.inr (.inl j)) = dy + cR (.inr (.inl j))) (hs : ∑ x, cR x = ∑ y, cC y) :
    ∑ n, cC (.inr (.inr n)) - ∑ n, cR (.inr (.inr n)) = m₁ • dx - m₂ • dy := by
  have hR : ∑ x, cR x = (m₁ • dx + ∑ i, cC (.inl i)) +
      (∑ j, cR (.inr (.inl j)) + ∑ n, cR (.inr (.inr n))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    congr 1
    simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hC : ∑ y, cC y = ∑ i, cC (.inl i) +
      ((m₂ • dy + ∑ j, cR (.inr (.inl j))) + ∑ n, cC (.inr (.inr n))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    congr 2
    simp only [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [hR, hC] at hs
  have e : ∑ n, cC (.inr (.inr n)) - ∑ n, cR (.inr (.inr n)) - (m₁ • dx - m₂ • dy) =
      -((m₁ • dx + ∑ i, cC (.inl i)) + (∑ j, cR (.inr (.inl j)) + ∑ n, cR (.inr (.inr n))) -
        (∑ i, cC (.inl i) +
          ((m₂ • dy + ∑ j, cR (.inr (.inl j))) + ∑ n, cC (.inr (.inr n))))) := by
    abel
  rw [hs, sub_self, neg_zero] at e
  exact sub_eq_zero.mp e

end Weights

/-! ## Two general lemmas -/

section General

/-- A linear form that is homogeneous for the weights `w` is homogeneous for the weights refined
by the total degree. -/
theorem isWeightedHomogeneous_refineW {σ G : Type*} (d : G) (w : σ → G →₀ ℤ)
    {g : MvPolynomial σ ℂ} {ω : G →₀ ℤ} (hg : IsWeightedHomogeneous w g ω)
    (h1 : g.IsHomogeneous 1) :
    IsWeightedHomogeneous (refineW d w) g (ω + Finsupp.single d 1) := by
  intro e he
  have hd : e.degree = 1 := degree_eq_of_isHomogeneous h1 he
  rw [weight_refineW, hg he, hd]
  simp

/-- The extension of an ideal to `α ⊕ σ` is the preimage of its extension to `α ⊕ τ` under the
renaming by a bijection `σ ≃ τ` of the second summand. -/
theorem map_rename_inl_eq_comap_sumCongr {α σ τ : Type*} (e : σ ≃ τ)
    (K : Ideal (MvPolynomial α ℂ)) :
    K.map (rename (Sum.inl : α → α ⊕ σ)) =
      (K.map (rename (Sum.inl : α → α ⊕ τ))).comap
        (rename (Equiv.sumCongr (Equiv.refl α) e)) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, Ideal.mem_comap, rename_rename]
    exact Ideal.mem_map_of_mem _ hf
  · intro g hg
    rw [Ideal.mem_comap] at hg
    have h2 : K.map (rename (Sum.inl : α → α ⊕ τ)) ≤
        (K.map (rename (Sum.inl : α → α ⊕ σ))).comap
          (rename (Equiv.sumCongr (Equiv.refl α) e).symm) := by
      rw [Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, Ideal.mem_comap, rename_rename]
      exact Ideal.mem_map_of_mem _ hf
    have h3 := h2 hg
    rw [Ideal.mem_comap, rename_rename, Equiv.symm_comp_self, rename_id_apply] at h3
    exact h3

/-- `BasePt.tc_comap` after an enumeration `fe` of the free coordinates: the tangent cone ideal
of `Y_{a+m₁, b+m₂} × ℂ^γ` at `(z, 0)` is the preimage of the tangent cone ideal of
`Y_{a,b} × ℂ^γ × ℂ^δ` at `0` under the surjective substitution `psi` followed by the renaming
of the free coordinates by `fe`. -/
theorem BasePt.tc_comap_enum {a b m₁ m₂ : ℕ} {γ δ : Type*}
    {eR eC : Fin (a + m₁ + (b + m₂) + 1) ≃ Blk m₁ m₂ (a + b + 1)}
    {z : YCoord (a + m₁ + (b + m₂) + 1) → ℂ} (hz : BasePt eR eC z)
    (fe : FreeIdx m₁ m₂ (a + b + 1) ≃ δ) :
    tcAt ((Yideal (a + m₁) (b + m₂)).map (rename (Sum.inl : _ → SrcV a b m₁ m₂ γ)))
        (Sum.elim z 0) =
      (tangentConeIdeal ((Yideal a b).map
        (rename (Sum.inl : _ → YCoord (a + b + 1) ⊕ (γ ⊕ δ))))).comap
        ((rename (Equiv.sumCongr (Equiv.refl (YCoord (a + b + 1)))
          (Equiv.sumCongr (Equiv.refl γ) fe))).comp (psi γ eR eC)) ∧
    Function.Surjective ((rename (Equiv.sumCongr (Equiv.refl (YCoord (a + b + 1)))
      (Equiv.sumCongr (Equiv.refl γ) fe))).comp (psi γ eR eC)) := by
  obtain ⟨hT, hsur⟩ := hz.tc_comap (γ := γ)
  have hJ := congrArg tangentConeIdeal
    (map_rename_inl_eq_comap_sumCongr (Equiv.sumCongr (Equiv.refl γ) fe) (Yideal a b))
  rw [tangentConeIdeal_comap_renameEquiv] at hJ
  rw [hJ] at hT
  refine ⟨hT, ?_⟩
  rw [AlgHom.coe_comp]
  exact (rename_surjective _ (Equiv.surjective _)).comp hsur

end General

/-! ## The two orderings of the boxes of a skew shape without squares -/

section Orderings

variable (ν lam : YoungDiagram)

/-- The boxes of `λ/ν` whose right neighbour is in `λ/ν`. -/
abbrev HEdge :=
  {c : ℕ × ℕ // c ∈ (skewCells ν lam).filter fun c => (c.1, c.2 + 1) ∈ skewCells ν lam}

/-- The boxes of `λ/ν` whose upper neighbour is in `λ/ν`. -/
abbrev VEdge :=
  {c : ℕ × ℕ // c ∈ (skewCells ν lam).filter fun c => (c.1 + 1, c.2) ∈ skewCells ν lam}

/-- An enumeration of the boxes of `λ/ν` with a right neighbour. -/
def hEquiv : HEdge ν lam ≃ Fin (skewHEdges ν lam) :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

/-- An enumeration of the boxes of `λ/ν` with an upper neighbour. -/
def vEquiv : VEdge ν lam ≃ Fin (skewVEdges ν lam) :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

variable {ν lam} {p : ℕ}

theorem hEdge_mem (c : HEdge ν lam) : c.val ∈ skewCells ν lam :=
  (Finset.mem_filter.mp c.property).1

theorem hEdge_right (c : HEdge ν lam) : step .x c.val ∈ skewCells ν lam :=
  (Finset.mem_filter.mp c.property).2

theorem vEdge_mem (c : VEdge ν lam) : c.val ∈ skewCells ν lam :=
  (Finset.mem_filter.mp c.property).1

theorem vEdge_up (c : VEdge ν lam) : step .y c.val ∈ skewCells ν lam :=
  (Finset.mem_filter.mp c.property).2

/-- In a skew shape without squares, a box `d` and the box `(d.1 + 1, d.2 + 1)` are not both in
the shape: the two boxes between them would be in the shape. -/
theorem NoSquare.not_diag (hsq : NoSquare ν lam) {d : ℕ × ℕ} (hd : d ∈ skewCells ν lam)
    (h : step .x (step .y d) ∈ skewCells ν lam) : False := by
  have hd' : d ∈ lam.cells \ ν.cells := hd
  have hl : step .x (step .y d) ∈ lam.cells := (Finset.mem_sdiff.mp h).1
  have hx : step .x d ∈ skewCells ν lam :=
    skew_step_mem ν lam .x .y (Finset.mem_sdiff.mp hd').2 (by rw [← step_comm]; exact hl)
  have hy : step .y d ∈ skewCells ν lam :=
    skew_step_mem ν lam .y .x (Finset.mem_sdiff.mp hd').2 hl
  exact hsq d hd hx hy h

/-- The boxes of `λ/ν` as columns of `A`, in three blocks: the boxes with a right neighbour,
the upper neighbours, and the boxes of `SourceEnd`. -/
def colFun (src : Fin p ≃ SourceEnd ν lam) : HEdge ν lam ⊕ (VEdge ν lam ⊕ Fin p) → Skew ν lam
  | .inl c => ⟨c.val, hEdge_mem c⟩
  | .inr (.inl d) => ⟨step .y d.val, vEdge_up d⟩
  | .inr (.inr n) => (src n).val

/-- The boxes of `λ/ν` as rows of `A`, in three blocks: the right neighbours, the boxes with an
upper neighbour, and the boxes of `TargetEnd`. -/
def rowFun (tgt : Fin p ≃ TargetEnd ν lam) : HEdge ν lam ⊕ (VEdge ν lam ⊕ Fin p) → Skew ν lam
  | .inl c => ⟨step .x c.val, hEdge_right c⟩
  | .inr (.inl d) => ⟨d.val, vEdge_mem d⟩
  | .inr (.inr n) => (tgt n).val

theorem colFun_bijective (hsq : NoSquare ν lam) (src : Fin p ≃ SourceEnd ν lam) :
    Function.Bijective (colFun src) := by
  constructor
  · intro x y h
    rcases x with c | d | n <;> rcases y with c' | d' | n'
    · have hv : c.val = c'.val := congrArg (fun z : Skew ν lam => z.val) h
      rw [Subtype.ext hv]
    · have hv : c.val = step .y d'.val := congrArg (fun z : Skew ν lam => z.val) h
      have h2 := hEdge_right c
      rw [hv] at h2
      exact (hsq.not_diag (vEdge_mem d') h2).elim
    · have hv : c.val = (src n').val.val := congrArg (fun z : Skew ν lam => z.val) h
      have h2 := hEdge_right c
      rw [hv] at h2
      exact ((src n').property.1 h2).elim
    · have hv : step .y d.val = c'.val := congrArg (fun z : Skew ν lam => z.val) h
      have h2 := hEdge_right c'
      rw [← hv] at h2
      exact (hsq.not_diag (vEdge_mem d) h2).elim
    · have hv : step .y d.val = step .y d'.val := congrArg (fun z : Skew ν lam => z.val) h
      rw [Subtype.ext (step_injective .y hv)]
    · have hv : step .y d.val = (src n').val.val := congrArg (fun z : Skew ν lam => z.val) h
      exact ((src n').property.2 ⟨d.val, vEdge_mem d⟩ hv).elim
    · have hv : (src n).val.val = c'.val := congrArg (fun z : Skew ν lam => z.val) h
      have h2 := hEdge_right c'
      rw [← hv] at h2
      exact ((src n).property.1 h2).elim
    · have hv : (src n).val.val = step .y d'.val := congrArg (fun z : Skew ν lam => z.val) h
      exact ((src n).property.2 ⟨d'.val, vEdge_mem d'⟩ hv.symm).elim
    · have hv : (src n).val = (src n').val := h
      rw [src.injective (Subtype.ext hv)]
  · intro c
    by_cases h1 : step .x c.val ∈ skewCells ν lam
    · exact ⟨.inl ⟨c.val, Finset.mem_filter.mpr ⟨c.property, h1⟩⟩, rfl⟩
    · by_cases h2 : ∃ d : Skew ν lam, step .y d.val = c.val
      · obtain ⟨d, hd⟩ := h2
        have hm : step .y d.val ∈ skewCells ν lam := by
          rw [hd]
          exact c.property
        exact ⟨.inr (.inl ⟨d.val, Finset.mem_filter.mpr ⟨d.property, hm⟩⟩), Subtype.ext hd⟩
      · have h3 : ∀ d : Skew ν lam, step .y d.val ≠ c.val := fun d hd => h2 ⟨d, hd⟩
        let s : SourceEnd ν lam := ⟨c, h1, h3⟩
        exact ⟨.inr (.inr (src.symm s)),
          congrArg (fun z : SourceEnd ν lam => z.val) (src.apply_symm_apply s)⟩

theorem rowFun_bijective (hsq : NoSquare ν lam) (tgt : Fin p ≃ TargetEnd ν lam) :
    Function.Bijective (rowFun tgt) := by
  constructor
  · intro x y h
    rcases x with c | d | n <;> rcases y with c' | d' | n'
    · have hv : step .x c.val = step .x c'.val := congrArg (fun z : Skew ν lam => z.val) h
      rw [Subtype.ext (step_injective .x hv)]
    · have hv : step .x c.val = d'.val := congrArg (fun z : Skew ν lam => z.val) h
      have h2 := vEdge_up d'
      rw [← hv, ← step_comm] at h2
      exact (hsq.not_diag (hEdge_mem c) h2).elim
    · have hv : step .x c.val = (tgt n').val.val := congrArg (fun z : Skew ν lam => z.val) h
      exact ((tgt n').property.2 ⟨c.val, hEdge_mem c⟩ hv).elim
    · have hv : d.val = step .x c'.val := congrArg (fun z : Skew ν lam => z.val) h
      have h2 := vEdge_up d
      rw [hv, ← step_comm] at h2
      exact (hsq.not_diag (hEdge_mem c') h2).elim
    · have hv : d.val = d'.val := congrArg (fun z : Skew ν lam => z.val) h
      rw [Subtype.ext hv]
    · have hv : d.val = (tgt n').val.val := congrArg (fun z : Skew ν lam => z.val) h
      have h2 := vEdge_up d
      rw [hv] at h2
      exact ((tgt n').property.1 h2).elim
    · have hv : (tgt n).val.val = step .x c'.val := congrArg (fun z : Skew ν lam => z.val) h
      exact ((tgt n).property.2 ⟨c'.val, hEdge_mem c'⟩ hv.symm).elim
    · have hv : (tgt n).val.val = d'.val := congrArg (fun z : Skew ν lam => z.val) h
      have h2 := vEdge_up d'
      rw [← hv] at h2
      exact ((tgt n).property.1 h2).elim
    · have hv : (tgt n).val = (tgt n').val := h
      rw [tgt.injective (Subtype.ext hv)]
  · intro c
    by_cases h1 : ∃ d : Skew ν lam, step .x d.val = c.val
    · obtain ⟨d, hd⟩ := h1
      have hm : step .x d.val ∈ skewCells ν lam := by
        rw [hd]
        exact c.property
      exact ⟨.inl ⟨d.val, Finset.mem_filter.mpr ⟨d.property, hm⟩⟩, Subtype.ext hd⟩
    · by_cases h2 : step .y c.val ∈ skewCells ν lam
      · exact ⟨.inr (.inl ⟨c.val, Finset.mem_filter.mpr ⟨c.property, h2⟩⟩), rfl⟩
      · have h3 : ∀ d : Skew ν lam, step .x d.val ≠ c.val := fun d hd => h1 ⟨d, hd⟩
        let s : TargetEnd ν lam := ⟨c, h2, h3⟩
        exact ⟨.inr (.inr (tgt.symm s)),
          congrArg (fun z : TargetEnd ν lam => z.val) (tgt.apply_symm_apply s)⟩

/-- The ordering of the boxes of `λ/ν` as columns of `A`, in the blocks of `colFun`. -/
def colE (hsq : NoSquare ν lam) (src : Fin p ≃ SourceEnd ν lam) :
    Skew ν lam ≃ Blk (skewHEdges ν lam) (skewVEdges ν lam) p :=
  (Equiv.ofBijective _ (colFun_bijective hsq src)).symm.trans
    (Equiv.sumCongr (hEquiv ν lam) (Equiv.sumCongr (vEquiv ν lam) (Equiv.refl _)))

/-- The ordering of the boxes of `λ/ν` as rows of `A`, in the blocks of `rowFun`. -/
def rowE (hsq : NoSquare ν lam) (tgt : Fin p ≃ TargetEnd ν lam) :
    Skew ν lam ≃ Blk (skewHEdges ν lam) (skewVEdges ν lam) p :=
  (Equiv.ofBijective _ (rowFun_bijective hsq tgt)).symm.trans
    (Equiv.sumCongr (hEquiv ν lam) (Equiv.sumCongr (vEquiv ν lam) (Equiv.refl _)))

variable (hsq : NoSquare ν lam) (src : Fin p ≃ SourceEnd ν lam) (tgt : Fin p ≃ TargetEnd ν lam)

theorem colE_symm_inl (i : Fin (skewHEdges ν lam)) :
    ((colE hsq src).symm (.inl i)).val = ((hEquiv ν lam).symm i).val := rfl

theorem colE_symm_mid (j : Fin (skewVEdges ν lam)) :
    ((colE hsq src).symm (.inr (.inl j))).val = step .y ((vEquiv ν lam).symm j).val := rfl

theorem colE_symm_last (n : Fin p) : (colE hsq src).symm (.inr (.inr n)) = (src n).val := rfl

theorem rowE_symm_inl (i : Fin (skewHEdges ν lam)) :
    ((rowE hsq tgt).symm (.inl i)).val = step .x ((hEquiv ν lam).symm i).val := rfl

theorem rowE_symm_mid (j : Fin (skewVEdges ν lam)) :
    ((rowE hsq tgt).symm (.inr (.inl j))).val = ((vEquiv ν lam).symm j).val := rfl

theorem rowE_symm_last (n : Fin p) : (rowE hsq tgt).symm (.inr (.inr n)) = (tgt n).val := rfl

/-- In the two orderings the matrix of `x` on the boxes of `λ/ν` is `diag(1, 0, 0)`. -/
theorem skewMat_x_blocks (x y : Blk (skewHEdges ν lam) (skewVEdges ν lam) p) :
    skewMat ν lam .x ((rowE hsq tgt).symm x) ((colE hsq src).symm y) =
      baseA ℂ (skewHEdges ν lam) (skewVEdges ν lam) p x y := by
  rcases y with j | y'
  · have e : step .x ((colE hsq src).symm (.inl j)).val = ((rowE hsq tgt).symm (.inl j)).val :=
      rfl
    have key : ((rowE hsq tgt).symm x).val = step .x ((colE hsq src).symm (.inl j)).val ↔
        x = .inl j := by
      rw [e]
      constructor
      · intro h
        exact (rowE hsq tgt).symm.injective (Subtype.ext h)
      · rintro rfl
        rfl
    rcases x with i | x'
    · simp [skewMat, key, baseA, Matrix.one_apply]
    · simp [skewMat, key, baseA]
  · have hno : ((rowE hsq tgt).symm x).val ≠ step .x ((colE hsq src).symm (.inr y')).val := by
      intro h
      have hm : step .x ((colE hsq src).symm (.inr y')).val ∈ skewCells ν lam := by
        rw [← h]
        exact ((rowE hsq tgt).symm x).property
      rcases y' with j | n
      · rw [colE_symm_mid] at hm
        exact hsq.not_diag (vEdge_mem _) hm
      · rw [colE_symm_last] at hm
        exact (src n).property.1 hm
    rcases x with i | x' <;> simp [skewMat, hno, baseA]

/-- In the two orderings the matrix of `y` on the boxes of `λ/ν` is `diag(0, 1, 0)`. -/
theorem skewMat_y_blocks (x y : Blk (skewHEdges ν lam) (skewVEdges ν lam) p) :
    skewMat ν lam .y ((colE hsq src).symm x) ((rowE hsq tgt).symm y) =
      baseB ℂ (skewHEdges ν lam) (skewVEdges ν lam) p x y := by
  rcases y with i | j | n
  · have hno : ((colE hsq src).symm x).val ≠ step .y ((rowE hsq tgt).symm (.inl i)).val := by
      intro h
      have hm : step .y ((rowE hsq tgt).symm (.inl i)).val ∈ skewCells ν lam := by
        rw [← h]
        exact ((colE hsq src).symm x).property
      rw [rowE_symm_inl, ← step_comm] at hm
      exact hsq.not_diag (hEdge_mem _) hm
    rcases x with i' | j' | n' <;> simp [skewMat, hno, baseB]
  · have e : step .y ((rowE hsq tgt).symm (.inr (.inl j))).val =
        ((colE hsq src).symm (.inr (.inl j))).val := rfl
    have key : ((colE hsq src).symm x).val =
        step .y ((rowE hsq tgt).symm (.inr (.inl j))).val ↔ x = .inr (.inl j) := by
      rw [e]
      constructor
      · intro h
        exact (colE hsq src).symm.injective (Subtype.ext h)
      · rintro rfl
        rfl
    rcases x with i' | j' | n' <;> simp [skewMat, key, baseB, Matrix.one_apply]
  · have hno : ((colE hsq src).symm x).val ≠
        step .y ((rowE hsq tgt).symm (.inr (.inr n))).val := by
      intro h
      have hm : step .y ((rowE hsq tgt).symm (.inr (.inr n))).val ∈ skewCells ν lam := by
        rw [← h]
        exact ((colE hsq src).symm x).property
      rw [rowE_symm_last] at hm
      exact (tgt n).property.1 hm
    rcases x with i' | j' | n' <;> simp [skewMat, hno, baseB]

end Orderings

/-! ## The rank reduction -/

section Reduction

variable {ν lam : YoungDiagram} {r l a b : ℕ}

/-- The point `yPoint ι` of the matrices of `x` and `y` on the boxes of `λ/ν` is the base point
`A = diag(1, 0, 0)`, `B = diag(0, 1, 0)`, `U = V = 0` in the orderings `rowE`, `colE`. -/
theorem basePt_yPoint
    (ι : Skew ν lam ≃ Fin (a + skewHEdges ν lam + (b + skewVEdges ν lam) + 1))
    (hsq : NoSquare ν lam) (src : Fin (a + b + 1) ≃ SourceEnd ν lam)
    (tgt : Fin (a + b + 1) ≃ TargetEnd ν lam) :
    BasePt (ι.symm.trans (rowE hsq tgt)) (ι.symm.trans (colE hsq src)) (yPoint ι) where
  A := by
    ext x y
    rw [← skewMat_x_blocks hsq src tgt x y]
    simp [blkA, ymatA, yPoint, skewPair]
  B := by
    ext x y
    rw [← skewMat_y_blocks hsq src tgt x y]
    simp [blkB, ymatB, yPoint, skewPair]
  U := rfl
  V := rfl

/-- An enumeration of the free coordinates of the rank reduction. Their number is
`(r + l + 1)² - (a + b + 1)²`. -/
def freeEquiv {m₁ m₂ : ℕ} (hh : r = a + m₁) (hv : l = b + m₂) :
    FreeIdx m₁ m₂ (a + b + 1) ≃ Fin ((r + l + 1) ^ 2 - (a + b + 1) ^ 2) :=
  Fintype.equivFinOfCardEq (by
    subst hh hv
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    apply Nat.eq_sub_of_add_eq
    ring)

/-- The weights `freeWt` have no component in the total degree when the weights of the indices
have none. -/
theorem freeWt_deg {m₁ m₂ : ℕ} (cR cC : Blk m₁ m₂ (a + b + 1) → TBasis →₀ ℤ)
    (hR : ∀ x, cR x TBasis.deg = 0) (hC : ∀ y, cC y TBasis.deg = 0)
    (f : FreeIdx m₁ m₂ (a + b + 1)) :
    freeWt (dirWt .x) (dirWt .y) cR cC f TBasis.deg = 0 := by
  rcases f with (⟨i, j⟩ | ⟨i, y⟩ | ⟨x, j⟩) | (⟨i, j⟩ | ⟨i, n⟩ | ⟨n, j⟩) <;>
    simp [freeWt, hR, hC, dirWt]

/-- The block data of the rank reduction for given orderings of the two sets of endpoints: the
free coordinates have the weights `freeWt` of the entries of `A` and `B` they replace, for the
degrees of the boxes in the orderings `rowE`, `colE`. -/
def rankBlockData (hh : r = a + skewHEdges ν lam) (hv : l = b + skewVEdges ν lam)
    (hsq : NoSquare ν lam) (src : Fin (a + b + 1) ≃ SourceEnd ν lam)
    (tgt : Fin (a + b + 1) ≃ TargetEnd ν lam) : BlockData r l a b ν lam where
  horizontal := hh
  vertical := hv
  square := hsq
  source := src
  target := tgt
  free j := freeWt (dirWt .x) (dirWt .y) (fun x => cellWt ((rowE hsq tgt).symm x).val)
    (fun y => cellWt ((colE hsq src).symm y).val) ((freeEquiv hh hv).symm j)
  degree j := freeWt_deg _ _ (fun _ => by simp [cellWt]) (fun _ => by simp [cellWt]) _

/-- The weights of the two pivots under `matrixHom n s`: the weights for equal lists `n = s`,
corrected by the difference of the sums of the two lists. -/
theorem matrixHom_pivots (n s : Fin (a + b + 1) → TBasis →₀ ℤ) :
    matrixHom n s (wY a b .U) = (∑ i, n i - ∑ i, s i) + wt2 ((a : ℤ) + 1) (-b) ∧
    matrixHom n s (wY a b .V) = wt2 (-a) ((b : ℤ) + 1) - (∑ i, n i - ∑ i, s i) := by
  have hd (i : Fin (a + b + 1)) : matrixHom n s (tt i i) = wt2 1 0 + (n i - s i) := by
    change matrixHom n s (wY a b (.A i i)) = _
    rw [(matrixHom_weights n s i i).1]
    have e : dirWt .x = wt2 1 0 := by simp [dirWt, wt2]
    rw [e]
    abel
  have hb : matrixHom n s bet = wt2 1 1 := by
    simp [matrixHom, bet, Finsupp.linearCombination_single]
  have hsum : matrixHom n s (∑ i, tt i i) =
      wt2 ((a : ℤ) + b + 1) 0 + (∑ i, n i - ∑ i, s i) := by
    rw [map_sum]
    simp only [hd, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, wt2_nsmul]
    push_cast
    congr 2
    ring
  constructor
  · show matrixHom n s (∑ i, tt i i - (b : ℤ) • bet) = _
    rw [map_sub, map_zsmul, hsum, hb, wt2_zsmul]
    have e : wt2 ((a : ℤ) + b + 1) 0 - wt2 ((b : ℤ) * 1) ((b : ℤ) * 1) = wt2 ((a : ℤ) + 1) (-b) := by
      rw [wt2_sub]
      congr 1 <;> ring
    rw [← e]
    abel
  · show matrixHom n s (((b : ℤ) + 1) • bet - ∑ i, tt i i) = _
    rw [map_sub, map_zsmul, hsum, hb, wt2_zsmul]
    have e : wt2 (((b : ℤ) + 1) * 1) (((b : ℤ) + 1) * 1) - wt2 ((a : ℤ) + b + 1) 0 =
        wt2 (-a) ((b : ℤ) + 1) := by
      rw [wt2_sub]
      congr 1 <;> ring
    rw [← e]
    abel

/-- **The rank reduction at the skew point** (Codex, `bdd_hook_germ.md`, §§4–5, for the tangent
cone; `52e4bc7`). Let `λ/ν` have no `2 × 2` square, `e_h` horizontal and `e_v` vertical edges,
and let `r = a + e_h`, `l = b + e_v`. For every ordering `ι` of the boxes of `λ/ν` and all
orderings of `SourceEnd` and `TargetEnd`, the tangent cone of `Y_{r,l} × ℂ^{l+r}` at the point
`(yPoint ι, 0)` is isomorphic to the tangent cone at `0` of `Y_{a,b} × ℂ^{l+r} × ℂ^N`,
`N = (r+l+1)² - (a+b+1)²`, by an isomorphism that is homogeneous for the weights of the plane
torus and the total degree. The isomorphism is induced by the linear substitution `psi` of
`HookRibbonBlockMaps` (`BasePt.tc_comap`) followed by an enumeration of the free coordinates.
No hypothesis of the hook route is used, and the proof has no admission.
-/
theorem rankReduction_holds (ι : Skew ν lam ≃ Fin (r + l + 1))
    (hh : r = a + skewHEdges ν lam) (hv : l = b + skewVEdges ν lam) (hsq : NoSquare ν lam)
    (src : Fin (a + b + 1) ≃ SourceEnd ν lam) (tgt : Fin (a + b + 1) ≃ TargetEnd ν lam) :
    RankReduction ι (rankBlockData hh hv hsq src tgt) := by
  subst hh hv
  -- the weights of the rows and columns in blocks
  let cR : Blk (skewHEdges ν lam) (skewVEdges ν lam) (a + b + 1) → TBasis →₀ ℤ :=
    fun x => cellWt ((rowE hsq tgt).symm x).val
  let cC : Blk (skewHEdges ν lam) (skewVEdges ν lam) (a + b + 1) → TBasis →₀ ℤ :=
    fun y => cellWt ((colE hsq src).symm y).val
  have h1 : ∀ i, cR (.inl i) = dirWt .x + cC (.inl i) := fun i => cellWt_step .x _
  have h2 : ∀ j, cC (.inr (.inl j)) = dirWt .y + cR (.inr (.inl j)) := fun j => cellWt_step .y _
  have hs : ∑ x, cR x = ∑ y, cC y :=
    (Equiv.sum_comp (rowE hsq tgt).symm (fun c => cellWt c.val)).trans
      (Equiv.sum_comp (colE hsq src).symm (fun c => cellWt c.val)).symm
  have hends := sum_ends h1 h2 hs
  -- the comparison of the tangent cones
  obtain ⟨hT, hsur⟩ := (basePt_yPoint ι hsq src tgt).tc_comap_enum
    (γ := Fin (b + skewVEdges ν lam) ⊕ Fin (a + skewHEdges ν lam))
    (freeEquiv (r := a + skewHEdges ν lam) (l := b + skewVEdges ν lam) rfl rfl)
  obtain ⟨e, he⟩ := exists_quotEquiv _ _ _ hT hsur
  refine ⟨e, fun v => ⟨_, ?_, he (X v)⟩⟩
  rw [AlgHom.comp_apply, psi_X]
  -- the weights of the pivots
  have hx : dirWt .x = wt2 1 0 := by simp [dirWt, wt2]
  have hy : dirWt .y = wt2 0 1 := by simp [dirWt, wt2]
  have hends' : ∑ i, cellWt (src i).val.val - ∑ i, cellWt (tgt i).val.val =
      wt2 (skewHEdges ν lam) (-(skewVEdges ν lam : ℤ)) := by
    refine hends.trans ?_
    rw [hx, hy, wt2_nsmul, wt2_nsmul, wt2_sub]
    congr 1 <;> ring
  -- the weights of the source coordinates
  have hsrc : chartWeights ι v =
      srcWt _ (ι.symm.trans (rowE hsq tgt)) (ι.symm.trans (colE hsq src)) (dirWt .x) (dirWt .y)
        (wt2 (((a + skewHEdges ν lam : ℕ) : ℤ) + 1) (-((b + skewVEdges ν lam : ℕ) : ℤ)))
        (wt2 (-((a + skewHEdges ν lam : ℕ) : ℤ)) (((b + skewVEdges ν lam : ℕ) : ℤ) + 1))
        cR cC (chartChanges (a + skewHEdges ν lam) (b + skewVEdges ν lam)) v := by
    rcases v with (⟨i, j⟩ | ⟨j, i⟩ | _ | _) | g
    · show _ = dirWt .x + cellWt ((colE hsq src).symm ((colE hsq src) (ι.symm j))).val -
        cellWt ((rowE hsq tgt).symm ((rowE hsq tgt) (ι.symm i))).val
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact (matrixHom_weights (fun i => cellWt (ι.symm i).val)
        (fun i => cellWt (ι.symm i).val) i j).1
    · show _ = dirWt .y + cellWt ((rowE hsq tgt).symm ((rowE hsq tgt) (ι.symm i))).val -
        cellWt ((colE hsq src).symm ((colE hsq src) (ι.symm j))).val
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact (matrixHom_weights (fun i => cellWt (ι.symm i).val)
        (fun i => cellWt (ι.symm i).val) i j).2
    · exact (skewHom_pivots ι).1
    · exact (skewHom_pivots ι).2
    · rfl
  -- the weights of the target coordinates
  have htgt : (Sum.elim (rankBlockData (r := a + skewHEdges ν lam) (l := b + skewVEdges ν lam)
        rfl rfl hsq src tgt).residual (rankBlockData rfl rfl hsq src tgt).smooth) ∘
        (Equiv.sumCongr (Equiv.refl (YCoord (a + b + 1)))
          (Equiv.sumCongr (Equiv.refl (Fin (b + skewVEdges ν lam) ⊕ Fin (a + skewHEdges ν lam)))
            (freeEquiv (r := a + skewHEdges ν lam) (l := b + skewVEdges ν lam) rfl rfl))) =
      tgtWt _ (dirWt .x) (dirWt .y)
        (wt2 (((a + skewHEdges ν lam : ℕ) : ℤ) + 1) (-((b + skewVEdges ν lam : ℕ) : ℤ)))
        (wt2 (-((a + skewHEdges ν lam : ℕ) : ℤ)) (((b + skewVEdges ν lam : ℕ) : ℤ) + 1))
        cR cC (chartChanges (a + skewHEdges ν lam) (b + skewVEdges ν lam)) := by
    funext w
    rcases w with (⟨n, n'⟩ | ⟨n, n'⟩ | _ | _) | g | f
    · exact (matrixHom_weights (fun i => cellWt (src i).val.val)
        (fun i => cellWt (tgt i).val.val) n n').1
    · exact (matrixHom_weights (fun i => cellWt (src i).val.val)
        (fun i => cellWt (tgt i).val.val) n' n).2
    · refine (matrixHom_pivots (fun i => cellWt (src i).val.val)
        (fun i => cellWt (tgt i).val.val)).1.trans ?_
      rw [hends', wt2_add]
      push_cast
      congr 1 <;> ring
    · refine (matrixHom_pivots (fun i => cellWt (src i).val.val)
        (fun i => cellWt (tgt i).val.val)).2.trans ?_
      rw [hends', wt2_sub]
      push_cast
      congr 1 <;> ring
    · rfl
    · exact congrArg (freeWt (dirWt .x) (dirWt .y) cR cC) (Equiv.symm_apply_apply
        (freeEquiv (r := a + skewHEdges ν lam) (l := b + skewVEdges ν lam) rfl rfl) f)
  show IsWeightedHomogeneous _ _ (chartWeights ι v + Finsupp.single TBasis.deg 1)
  rw [hsrc]
  refine isWeightedHomogeneous_refineW _ _ (ProductAux.isWeightedHomogeneous_rename _ _ ?_)
    ((psiV_isHomogeneous _ _ _ v).rename_isHomogeneous)
  rw [htgt]
  exact psiV_weighted _ _ _ _ _ _ h1 h2 v

end Reduction

end SymFun.HookRibbon
