import StanleyConj.GenKTTTorusLift
import StanleyConj.GenKTTRestrict
import StanleyConj.GenKTTJointWeights

/-!
# Simultaneous generators for two plane actions with a common axis

Let two plane actions by automorphisms of an algebra `R` have the same horizontal action, and let
both preserve a finite dimensional subspace `W`. In the application `R` is the coordinate ring of
a cone and `W` its space of linear forms. This file finds an automorphism of `R` and a finite
family spanning `W` that consists of weight vectors for the first action, with images that are
weight vectors for the second. The horizontal weights agree.

The proof conjugates the restricted actions on `W` (`GenKTTJointWeights`). The conjugating element
is a word in the restricted operators, so it lifts to an automorphism of `R` (`GenKTTTorusLift`).
The ring may have nilpotents.
-/

namespace UnionCorr.KTT.Tori
variable {R : Type} [CommRing R] [Algebra ℂ R] {ι κ : Type}

/-- Let `H`, `A` and `B` be families of automorphisms of an algebra `R`, and let `W` be a
finite dimensional subspace. Suppose `W` is spanned by joint weight vectors `p i` of `(H, A)`,
and also by joint weight vectors `q j` of `(H, B)`, all with integral weights. Then there are
an automorphism `a` of `R` and a finite family `x i` spanning `W` such that

* `x i` has weight `r i` for `H` and `s i` for `A`;
* `a (x i)` lies in `W` and has weight `r i` for `H` and `t i` for `B`.

The horizontal weights `r i` are the same on both sides. The families `p` and `q` may have
different sizes. -/
theorem joint_algebra (W : Submodule ℂ R) [FiniteDimensional ℂ W]
    (H A B : ℂˣ → R ≃ₐ[ℂ] R) (p : ι → R) (q : κ → R)
    (hp : Submodule.span ℂ (Set.range p) = W) (hq : Submodule.span ℂ (Set.range q) = W)
    (hp' : ∀ i, ∃ r s : ℤ, (∀ c : ℂˣ, H c (p i) = (↑(c ^ r) : ℂ) • p i) ∧
      (∀ c : ℂˣ, A c (p i) = (↑(c ^ s) : ℂ) • p i))
    (hq' : ∀ i, ∃ r t : ℤ, (∀ c : ℂˣ, H c (q i) = (↑(c ^ r) : ℂ) • q i) ∧
      (∀ c : ℂˣ, B c (q i) = (↑(c ^ t) : ℂ) • q i)) :
    ∃ (a : R ≃ₐ[ℂ] R) (n : ℕ) (x : Fin n → R) (r s t : Fin n → ℤ),
      Submodule.span ℂ (Set.range x) = W ∧ ∀ i, a (x i) ∈ W ∧
        (∀ c : ℂˣ, H c (x i) = (↑(c ^ r i) : ℂ) • x i) ∧
        (∀ c : ℂˣ, A c (x i) = (↑(c ^ s i) : ℂ) • x i) ∧
        (∀ c : ℂˣ, H c (a (x i)) = (↑(c ^ r i) : ℂ) • a (x i)) ∧
        (∀ c : ℂˣ, B c (a (x i)) = (↑(c ^ t i) : ℂ) • a (x i)) := by
  obtain ⟨h,u,hu,hh,hA⟩ := restrict_plane W H A p hp hp'
  obtain ⟨k,v,hv,hk,hB⟩ := restrict_plane W H B q hq hq'
  have he : k = h := funext fun c => LinearEquiv.ext fun y =>
    Subtype.ext ((hk c y).trans (hh c y).symm)
  subst k
  obtain ⟨g,hg,n,x,r,s,t,hx,hw⟩ := joint_weights hu hv
  obtain ⟨a,ha⟩ := lift_word (g := g) (S :=
      (Set.range h ∪ Set.range u) ∪ (Set.range h ∪ Set.range v)) (by
    rintro _ ((⟨c,rfl⟩ | ⟨c,rfl⟩) | (⟨c,rfl⟩ | ⟨c,rfl⟩))
    · exact ⟨H c,hh c⟩
    · exact ⟨A c,hA c⟩
    · exact ⟨H c,hh c⟩
    · exact ⟨B c,hB c⟩) hg
  refine ⟨a,n,W.subtype ∘ x,r,s,t,?_,?_⟩
  · rw [Set.range_comp,← Submodule.map_span,hx,Submodule.map_top,Submodule.range_subtype]
  intro i
  obtain ⟨hr,hs,ht⟩ := hw i
  simp only [Function.comp_apply,Submodule.subtype_apply,← ha]
  refine ⟨(g.symm (x i)).property,?_,?_,?_,?_⟩
  · intro c
    rw [← hh,hr]
    rfl
  · intro c
    rw [← hA,hs]
    rfl
  · intro c
    rw [← hh,horizontal_symm hu hv hg,hr,map_smul]
    rfl
  · intro c
    rw [← hB,ht]
    rfl

end UnionCorr.KTT.Tori
