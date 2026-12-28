import StanleyConj.GenKTTLinearForms

/-!
# A basis from two classes of generators

A finite family of vectors, each satisfying one of two conditions, contains a basis of its span,
and the members of this basis can be grouped by the condition they satisfy. In `GenKTTPureForms`
the vectors are linear forms on the cone of the parent, and the condition is that the image in the
product involves the variables of one child only.
-/

namespace UnionCorr.KTT

/-- Let `x` be a finite family in a complex vector space, each member of which satisfies `P` or
`Q`. Then the span of `x` has a finite basis made up of a family `a` whose members satisfy `P`
and a family `b` whose members satisfy `Q`. Either family may be empty. -/
theorem partition_basis {V : Type} [AddCommGroup V] [Module ℂ V]
    {ν : Type} [Fintype ν] (x : ν → V) (P Q : V → Prop)
    (h : ∀ i, P (x i) ∨ Q (x i)) :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (a : ι → V) (b : κ → V),
      (∀ i, P (a i)) ∧ (∀ j, Q (b j)) ∧ LinearIndependent ℂ (Sum.elim a b) ∧
      Submodule.span ℂ (Set.range (Sum.elim a b)) = Submodule.span ℂ (Set.range x) := by
  classical
  obtain ⟨s,hs,he,hl⟩ := exists_linearIndependent ℂ (Set.range x)
  let _ : Fintype s := ((Set.finite_range x).subset hs).fintype
  let p : s → Prop := fun z => P z.val
  let E := Equiv.sumCompl p
  let a := fun z : Subtype p => z.val.val
  let b := fun z : {z : s // ¬ p z} => z.val.val
  have hab : Sum.elim a b = (Subtype.val : s → V) ∘ E := by
    funext z
    cases z <;> rfl
  refine ⟨_,_,inferInstance,inferInstance,a,b,fun i => i.property,?_,?_,?_⟩
  · intro j
    have h' : P j.val.val ∨ Q j.val.val := by
      obtain ⟨i,hi⟩ := hs j.val.property
      rw [← hi]
      exact h i
    exact h'.resolve_left j.property
  · rw [hab]
    exact hl.comp E E.injective
  · rw [hab,E.surjective.range_comp,Subtype.range_coe,he]

end UnionCorr.KTT
