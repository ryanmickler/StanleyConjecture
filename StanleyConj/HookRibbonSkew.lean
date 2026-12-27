import StanleyConj.HookRibbonCore
import StanleyConj.HookRibbonGerm
import StanleyConj.WGAOnto

/-!
# The monomial point of the unreduced hook model

Codex, `bdd_hook_germ.md` §§1, 4–5, (2)–(3) at `52e4bc7` (13 December
2026). The two matrices at the skew module have ranks equal to the edge
counts. Their products vanish exactly when the skew diagram has no
square. We use the library's French coordinates, where multiplication by
`y` increases the row.
-/

namespace SymFun.HookRibbon

open UnionCorr Window WGA.Onto Geo

variable {ν lam : YoungDiagram} {a b p : ℕ}

/-- The rank of a skew shift equals the number of boxes whose
successor in its direction still belongs to the skew diagram. -/
theorem skewMat_rank (ν lam : YoungDiagram) (d : Dir) :
    (skewMat ν lam d).rank =
      ((skewCells ν lam).filter fun c => step d c ∈ skewCells ν lam).card := by
  classical
  let E := (skewCells ν lam).filter fun c => step d c ∈ skewCells ν lam
  let target : E → Skew ν lam := fun c => ⟨step d c.val, (Finset.mem_filter.mp c.property).2⟩
  have hinj : Function.Injective target := fun _ _ he =>
    Subtype.ext (step_injective d (congrArg Subtype.val he))
  let v : E → (Skew ν lam → ℂ) := fun c => Pi.single (target c) 1
  have hi : LinearIndependent ℂ v := by
    convert (Pi.basisFun ℂ (Skew ν lam)).linearIndependent.comp target hinj using 1
    funext i
    simp [v]
  have he (c : Skew ν lam) (hc : c.val ∈ E) :
      (skewMat ν lam d).col c = v ⟨c.val, hc⟩ := by
    funext k
    simp [Matrix.col, skewMat, v, Pi.single_apply, Subtype.ext_iff, target]
  have hs : Submodule.span ℂ (Set.range (skewMat ν lam d).col) =
      Submodule.span ℂ (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨c,rfl⟩
      by_cases hc : c.val ∈ E
      · exact Submodule.subset_span ⟨⟨c.val,hc⟩, (he c hc).symm⟩
      · have hz : (skewMat ν lam d).col c = 0 := by
          funext k
          have hn : k.val ≠ step d c.val := fun hk =>
            hc (Finset.mem_filter.mpr ⟨c.property, hk ▸ k.property⟩)
          simp [Matrix.col, skewMat, hn]
        rw [hz]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨c,rfl⟩
      exact Submodule.subset_span ⟨⟨c.val,(Finset.mem_filter.mp c.property).1⟩, he _ c.property⟩
  rw [Matrix.rank, Matrix.range_mulVecLin, hs, finrank_span_eq_card hi]
  exact Fintype.card_coe E

/-- A skew square consists of a box, its right and upper neighbours
and their common successor. -/
def NoSquare (ν lam : YoungDiagram) : Prop :=
  ∀ c ∈ skewCells ν lam, step .x c ∈ skewCells ν lam → step .y c ∈ skewCells ν lam →
    step .x (step .y c) ∉ skewCells ν lam

/-- The `xy` shift vanishes precisely when there is no skew square.
If both diagonal endpoints occur, the Young diagram condition forces
the two intermediate boxes. -/
theorem skewMat_mul_eq_zero_iff (ν lam : YoungDiagram) :
    skewMat ν lam .x * skewMat ν lam .y = 0 ↔ NoSquare ν lam := by
  rw [skewMat_eq, skewMat_eq]
  constructor
  · intro hm c hc _ hy hxy
    have he := Matrix.ext_iff.mpr hm ⟨_,hxy⟩ ⟨_,hc⟩
    rw [shift_mul_shift, ite_eq_left ⟨hy, rfl⟩, Matrix.zero_apply] at he
    exact one_ne_zero he
  · intro hn
    ext k c
    rw [shift_mul_shift, Matrix.zero_apply, ite_eq_right]
    rintro ⟨hy,hk⟩
    have hd : step .x (step .y c.val) ∈ skewCells ν lam := hk ▸ k.property
    have hx := skew_step_mem ν lam .x .y (Finset.mem_sdiff.mp c.property).2
      (Finset.mem_sdiff.mp hd).1
    exact hn _ c.property hx hy hd

/-- The point of the two-matrix ambient space obtained by ordering the
skew boxes. The first matrix shifts right and the second shifts up. -/
noncomputable def skewPair (ι : Skew ν lam ≃ Fin p) : NCoord p → ℂ
  | .A i j => skewMat ν lam .x (ι.symm i) (ι.symm j)
  | .B j i => skewMat ν lam .y (ι.symm j) (ι.symm i)

/-- The horizontal and vertical counts are exactly the ranks removed
by the two block eliminations, in any ordering of the skew basis. -/
theorem skewPair_ranks (ι : Skew ν lam ≃ Fin p) :
    (matA (skewPair ι)).rank = skewHEdges ν lam ∧
    (matB (skewPair ι)).rank = skewVEdges ν lam := by
  constructor
  · exact (Matrix.rank_submatrix (skewMat ν lam .x) ι.symm ι.symm).trans
      (skewMat_rank ν lam .x)
  · exact (Matrix.rank_submatrix (skewMat ν lam .y) ι.symm ι.symm).trans
      (skewMat_rank ν lam .y)

/-- Membership of the monomial pair in the rank-bounded circular
complex before rank reduction is equivalent to the three combinatorial
conditions of the hook germ. This is a statement about `Zset` only. -/
theorem skewPair_mem_Zset_iff (ι : Skew ν lam ≃ Fin (a+b+1)) :
    skewPair ι ∈ Zset a b ↔
      NoSquare ν lam ∧ skewHEdges ν lam ≤ a ∧ skewVEdges ν lam ≤ b := by
  have hA : matA (skewPair ι) = (skewMat ν lam .x).submatrix ι.symm ι.symm := rfl
  have hB : matB (skewPair ι) = (skewMat ν lam .y).submatrix ι.symm ι.symm := rfl
  obtain ⟨hr,hs⟩ := skewPair_ranks ι
  rw [Zset, Set.mem_ofPred_eq, hr, hs]
  simp only [hA, hB, Matrix.submatrix_mul_equiv,
    ← skewMat_comm, and_self_left]
  rw [← skewMat_mul_eq_zero_iff]
  have he (M : Matrix (Skew ν lam) (Skew ν lam) ℂ) :
      M.submatrix ι.symm ι.symm = 0 ↔ M = 0 := by
    constructor
    · intro hm
      ext i j
      simpa using Matrix.ext_iff.mpr hm (ι i) (ι j)
    · rintro rfl
      rfl
  rw [he]

end SymFun.HookRibbon
