import StanleyConj.HookRibbonInitialPathOverlay

/-!
# Reading the two matrix blocks of an ordered completion

Codex, `bdd_circular_loops.md` §5 (6)–(8), at 52e4bc7 (unpublished).
Each physical X has its usual index. A physical Y has the reversed index
among the second grid's local X inputs. We check the signs and the exact
cost of each matrix coordinate.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Tours Finset Matrix

variable {p a b : ℕ} {S T : Finset (LSite p)}

/-- Source input slot of a physical matrix entry. -/
def pathFrom : NCoord p → Blank p
  | .A _ i => (false,i)
  | .B _ i => (true,i.rev)

/-- Target input slot of a physical matrix entry. -/
def pathTo : NCoord p → Blank p
  | .A i _ => (true,i.rev)
  | .B i _ => (false,i)

/-- The local slots encode the directed physical endpoints. -/
theorem path_endpoints (c : NCoord p) :
    (pathPos true (pathFrom c),pathPos true (pathTo c)) = arrowEnds c := by
  cases c <;> simp [pathFrom,pathTo,pathPos,physicalX,arrowEnds,Fin.val_rev] <;> omega

/-- The displacement along a coordinate's own line is its unsigned length. -/
theorem path_length (c : NCoord p) :
    let s := sitePos (coordSite c)
    (pathPos s (pathTo c) : ℤ) - pathPos s (pathFrom c) = arrowLength c := by
  have he := arrowEnds_sub c
  rw [← path_endpoints] at he
  have h₁ := pathPos_reflect true (pathFrom c)
  have h₂ := pathPos_reflect true (pathTo c)
  dsimp only
  cases hs : sitePos (coordSite c) <;> simp [signedStep,hs] at he h₁ h₂ ⊢ <;> omega

/-- For a nonzero coordinate in the seed the reflected edge lookup
is precisely a directed arc of the corresponding side. -/
theorem matchedArrow_iff_pathArc (c : NCoord p) :
    MatchedArrow (label S) (label T) c ↔
      pathArc S T (sitePos (coordSite c)) (pathTo c) (pathFrom c) := by
  rw [MatchedArrow,arrowEdge,← path_endpoints]
  cases hs : sitePos (coordSite c)
  · have h₁ := pathPos_reflect true (pathFrom c)
    have h₂ := pathPos_reflect true (pathTo c)
    simp only [Bool.not_true] at h₁ h₂
    simp only [pathArc,Bool.false_eq_true,↓reduceIte,reflectedEdges,List.mem_map,Prod.swap_prod_mk]
    constructor
    · rintro ⟨⟨x,y⟩,hm,he⟩
      obtain ⟨hlt,hb,_⟩ := (label_matching _).arc _ hm
      simp only [Prod.ext_iff] at he hlt hb
      rwa [show pathPos false (pathFrom c) = x by omega,
        show pathPos false (pathTo c) = y by omega]
    · intro hm
      exact ⟨_,hm,by simp only [Prod.ext_iff]; omega⟩
  · rfl

/-- Read the odd matrix as a pair of physical blocks. -/
def pathRead (D : Matrix (Blank p) (Blank p) ℂ) (c : NCoord p) :=
  D (pathTo c) (pathFrom c)

/-- An odd square-zero matrix on the physical slots has both block
products zero. The middle Y summation is reindexed by reflection. -/
theorem pathRead_products {D : Matrix (Blank p) (Blank p) ℂ}
    (hodd : ∀ i j : Blank p, D i j ≠ 0 → i.1 ≠ j.1) (hz : D*D = 0) :
    matA (pathRead D) * matB (pathRead D) = 0 ∧ matB (pathRead D) * matA (pathRead D) = 0 := by
  have hd (t : Bool) (i j : Fin p) : D (t,i) (t,j) = 0 :=
    of_not_not fun h => hodd _ _ h rfl
  have he (t : Bool) (i j : Fin p) :
      ∑ k, D (t,i) (!t,k) * D (!t,k) (t,j) = 0 := by
    have hh := congrArg (fun M : Matrix (Blank p) (Blank p) ℂ => M (t,i) (t,j)) hz
    cases t <;> simpa [Matrix.mul_apply,Blank,Fintype.sum_prod_type,Fintype.sum_bool,hd] using hh
  constructor
  · ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    exact he true i.rev j.rev
  · ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    exact (Equiv.sum_comp Fin.revPerm (fun k : Fin p =>
      D (false,i) (true,k) * D (true,k) (false,j))).trans (he false i j)

/-- The physical cut gives exactly the unbalanced cut used in rank
recovery, with the second index set reflected. -/
theorem pathRead_unbalanced {L R : List (ℕ × ℕ)} (P : PathSlots a b L R)
    (hc : compatible (a+b+1) L R = true)
    {D : Matrix (Blank (a+b+1)) (Blank (a+b+1)) ℂ}
    (hcut : ∀ i j : Blank (a+b+1), D i j ≠ 0 → (P.chosen i.1 i.2 ↔ P.chosen j.1 j.2)) :
    UnbalancedCut (pathRead D) := by
  classical
  let U := univ.filter (P.chosen false)
  let V := univ.filter (fun i : Fin (a+b+1) => P.chosen true i.rev)
  refine ⟨U,V,?_,?_,?_⟩
  · have he : V.card = (univ.filter (P.chosen true)).card := by
      apply Finset.card_equiv Fin.revPerm
      intro i
      simp [V]
    rw [he]
    exact (P.imbalance hc).le
  · intro i j h
    simp only [V,U,mem_filter,mem_univ,true_and]
    exact hcut (true,i.rev) (false,j) h
  · intro i j h
    simp only [V,U,mem_filter,mem_univ,true_and]
    exact hcut (false,i) (true,j.rev) h

end SymFun.HookRibbon.Circular
