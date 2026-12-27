import StanleyConj.HookRibbonInitialRectangleCount
import StanleyConj.HookRibbonInitialEndpointFamily

/-!
# Completing the interval kernel columns to a basis

Codex, `bdd_circular_facets.md` §4 after (4), at 52e4bc7 (unpublished).
In the completed basis the outgoing matrix has its old selected columns
and zero elsewhere. Its arbitrary incoming column values can now be
compared with (5) using a fixed linear map.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix

variable {p : ℕ} {S : Finset (LSite p)} {pos t : Bool} {x : NCoord p → ℂ}
  {J : Fin p → Fin p} {K A : Matrix (Fin p) (Fin p) ℂ}

/-- Keep the columns in I and set the other columns to zero. -/
def retainCols (I : Finset (Fin p)) (A : Matrix (Fin p) (Fin p) ℂ) :=
  Matrix.of fun r i => if i ∈ I then A r i else 0

/-- The basis constraints shared by all the specializations of (5).
The last coefficient is needed only outside the selected columns. -/
structure OutgoingBasis (I : Finset (Fin p)) (J : Fin p → Fin p)
    (K : Matrix (Fin p) (Fin p) ℂ) : Prop where
  /-- Each column starts at its own position. -/
  lower : K.IsLowerTriangular
  /-- Its first coefficient is one. -/
  diag : ∀ i, K i i = 1
  /-- The support ends at or before J. -/
  bound : ∀ i j, J i < j → K j i = 0
  /-- On the unselected columns the end is attained. -/
  terminal : ∀ i ∉ I, K (J i) i ≠ 0

/-- Construct the basis including the standard vectors at selected
positions. The matrix on the right has zero columns at all the
kernel starts. -/
theorem KernelEnds.outgoingBasis (hJ : KernelEnds S t J) (hx : x ∈ lineExact pos S) :
    ∃ K, OutgoingBasis (markedColumns S t) J K ∧
      localBlocks pos x t * K = retainCols (markedColumns S t) (localBlocks pos x t) := by
  let I := markedColumns S t
  let A := localBlocks pos x t
  have ex (i : Fin p) : ∃ v : Fin p → ℂ, (i ∈ I → ∀ j, v j = if j = i then 1 else 0) ∧
      (i ∉ I → KernelColumn A i (J i).val v) := by
    by_cases hi : i ∈ I
    · exact ⟨fun j => if j = i then 1 else 0,fun _ _ => rfl,fun h => (h hi).elim⟩
    obtain ⟨v,hv⟩ := (hJ.relation_iff hx i _).mpr ⟨hi,le_refl _⟩
    exact ⟨v,fun h => (hi h).elim,fun _ => hv⟩
  choose v hstd hker using ex
  let K := Matrix.of fun j i => v i j
  refine ⟨K,⟨?_,?_,?_,fun i hi => hJ.last_ne hx (hker i hi)⟩,?_⟩
  · intro j i h
    change j < i at h
    change v i j = 0
    by_cases hi : i ∈ I
    · simp [hstd i hi,h.ne]
    exact of_not_not fun hn => h.not_ge ((hker i hi).bounds j hn).1
  · intro i
    change v i i = 1
    by_cases hi : i ∈ I
    · simp [hstd i hi]
    exact (hker i hi).first
  · intro i j hj
    change v i j = 0
    by_cases hi : i ∈ I
    · simp [hstd i hi,((hJ.le i).trans_lt hj).ne']
    exact of_not_not fun hn => hj.not_ge ((hker i hi).bounds j hn).2
  · ext r i
    change (A * K) r i = retainCols I A r i
    rw [Matrix.mul_apply,retainCols,Matrix.of_apply]
    by_cases hi : i ∈ I
    · simp [hi,K,hstd i hi]
    · rw [ite_eq_right hi]
      have he := congrFun (hker i hi).relation r
      simpa only [K,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        Matrix.col_apply,Pi.zero_apply,mul_comm] using he

/-- Extend selected values back to all the columns by specifying
the kernel basis. -/
def restoreCols (I : Finset (Fin p)) (K A : Matrix (Fin p) (Fin p) ℂ) :=
  retainCols I A * K.adjugate

/-- At exact ranks there is a unitriangular basis with the prescribed
ends whose extension map fixes the original point. -/
theorem KernelEnds.restore (hJ : KernelEnds S t J) (hx : x ∈ lineExact pos S) :
    ∃ K, OutgoingBasis (markedColumns S t) J K ∧
      restoreCols (markedColumns S t) K (localBlocks pos x t) = localBlocks pos x t := by
  obtain ⟨K,hK,he⟩ := hJ.outgoingBasis hx
  have hd : K.det = 1 := by
    rw [det_of_isLowerTriangular _ hK.lower]
    simp [hK.diag]
  exact ⟨K,hK,by rw [restoreCols,← he,Matrix.mul_assoc,Matrix.mul_adjugate,hd,one_smul,
    Matrix.mul_one]⟩

/-- With a fixed kernel basis, restoring the remaining columns
respects affine specializations. -/
theorem restoreCols_affine (I : Finset (Fin p)) (K A B : Matrix (Fin p) (Fin p) ℂ)
    (z : ℂ) : restoreCols I K (A + z • B) = restoreCols I K A + z • restoreCols I K B := by
  have he : retainCols I (A + z • B) = retainCols I A + z • retainCols I B := by
    ext r i
    by_cases hi : i ∈ I <;> simp [retainCols,hi]
  rw [restoreCols,he,Matrix.add_mul,Matrix.smul_mul,restoreCols,restoreCols]

end SymFun.HookRibbon.Circular
