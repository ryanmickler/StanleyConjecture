import StanleyConj.HookRibbonLineTangentRank
import StanleyConj.HookRibbonInitialPath

/-!
# The linearized square-zero equations at a matching

On a pair of arrows, each product in the linearization reduces to
one summand. The two coefficients are the same nonzero matching
weight. Cancelling this weight yields the last equation for the
strict shear calculation on either line, including the reflected
line of weight minus one.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours

open Geo Finset MvPolynomial

variable {p a b : ℕ} {S : Finset (LSite p)} {pos : Bool}
variable {U : Finset (LSite (a+b+1))} {v : NCoord (a+b+1) → ℂ}

/-- Within one colour the vertex position determines the index. -/
theorem vertexPos_injective (c : Bool) : Function.Injective (vertexPos (p := p) c) := by
  intro i j he
  unfold vertexPos at he
  apply Fin.ext
  omega

/-- At a pair of matched arrows, both terms of the derivative of
the matrix product reduce to the entry indicated by the matching. -/
theorem LineTangent.square_entry (D : LineTangent a b pos U v) (c : Bool)
    (s d k t : Fin (a+b+1))
    (hs : (vertexPos (!c) s, vertexPos c d) ∈ label U)
    (ht : (vertexPos c k, vertexPos (!c) t) ∈ label U) :
    lineVariation pos v (vertexPos (!c) s) (vertexPos c k) +
      lineVariation pos v (vertexPos c d) (vertexPos (!c) t) = 0 := by
  have h := D.relations _ (pathSum_mem pos c s t)
  simp only [pathTerm, map_sum, D.leibniz, D.entry, D.change, Bool.not_not, sum_add_distrib] at h
  have row (j : Fin (a+b+1)) :
      (vertexPos c j, vertexPos (!c) t) ∈ label U ↔ j = k :=
    ⟨fun hj => vertexPos_injective c ((label_matching U).same_end hj ht),by rintro rfl; exact ht⟩
  have col (j : Fin (a+b+1)) :
      (vertexPos (!c) s, vertexPos c j) ∈ label U ↔ j = d :=
    ⟨fun hj => vertexPos_injective c ((label_matching U).same_start hj hs),by rintro rfl; exact hs⟩
  simp only [row,col,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,← mul_add] at h
  exact (mul_eq_zero.mp h).resolve_left D.nonzero

/-- An entry between vertices of the same colour is zero by definition. -/
theorem lineVariation_same {R : Type*} [Zero R] (pos : Bool) (v : NCoord p → R)
    {i j : ℕ} (h : i%2 = j%2) : lineVariation pos v i j = 0 := by
  simp [lineVariation,h]

/-- The linearized square-zero equations in positions, with no
ordering assumption between the two arcs. -/
theorem LineTangent.square (D : LineTangent a b pos U v) (s d k t : ℕ)
    (hs : (s,d) ∈ label U) (ht : (k,t) ∈ label U) :
    lineVariation pos v s k + lineVariation pos v d t = 0 := by
  obtain ⟨hsd,hd,h₁,_⟩ := (label_matching U).arc _ hs
  obtain ⟨hkt,hb,h₂,_⟩ := (label_matching U).arc _ ht
  simp only at hsd hd h₁ hkt hb h₂
  by_cases h : s%2 = k%2
  · rw [lineVariation_same _ _ h,lineVariation_same _ _ (show d%2 = t%2 by omega),zero_add]
  obtain ⟨c,x,y,hx,hy⟩ := opposite_indices (hkt.trans hb) hb h₂
  obtain ⟨e,i,j,hi,hj⟩ := opposite_indices (hsd.trans hd) hd h₁
  subst s d k t
  rw [vertexPos_mod,vertexPos_mod] at h
  have he : e = !c := by cases e <;> cases c <;> simp_all
  subst e
  rw [Bool.not_not] at hs ⊢
  exact D.square_entry c i j x y hs ht

/-- **Tangent equations on either line.** A variation on a full
line satisfying the differentiated circular relations obeys all
three hypotheses for the strict triangular commutator formula. -/
theorem LineTangent.equations (D : LineTangent a b pos U v) (h : FullLine a b pos U) :
    Matching.TangentEquations (label U) (lineVariation pos v) where
  triangular := by
    intro s t hst
    simp [lineVariation, not_lt.mpr hst]
  rank := D.rank h
  square := D.square

end SymFun.HookRibbon.Circular.Tours
