import StanleyConj.DolegaEndpointsSchurFrobenius
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Maschke

/-!
# Removing the common part of two representations

Let A and B be representations of the symmetric group. If there is a nonzero equivariant map from A
to B, its image is a summand of both, by Maschke's theorem, and can be removed from both without
changing the difference of the Frobenius characteristics. Repeating this gives two representations
with the same difference and no nonzero equivariant map between them.
-/

namespace Dolega.Endpoints.Schur
noncomputable section

open SymFun Equiv Finset Module
open scoped Classical

variable {L : Type} [Fintype L]

/-- If the characters add, so do the characteristics. -/
theorem ch_add {A B C : FDRep ℂ (Perm L)}
    (h : ∀ g, A.character g = B.character g + C.character g) : ch A = ch B + ch C := by
  simp only [ch, frobenius, h, add_smul, sum_add_distrib, smul_add]

/-- The characteristic of a direct sum is the sum of the characteristics. -/
theorem ch_prod (A B : FDRep ℂ (Perm L)) : ch (FDRep.of (Representation.prod A.ρ B.ρ)) = ch A + ch B :=
  ch_add fun g => LinearMap.trace_prodMap' (A.ρ g) (B.ρ g)

/-- A subrepresentation as a representation. -/
def sub {A : FDRep ℂ (Perm L)} (U : Subrepresentation A.ρ) : FDRep ℂ (Perm L) :=
  FDRep.of U.toRepresentation

/-- Every subrepresentation has an invariant complement, by Maschke's theorem. -/
theorem complement {A : FDRep ℂ (Perm L)} (U : Subrepresentation A.ρ) :
    ∃ W : Subrepresentation A.ρ, IsCompl U.toSubmodule W.toSubmodule := by
  let : Representation.IsSemisimpleRepresentation A.ρ :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule A.ρ).mpr
      inferInstance
  obtain ⟨W,hW⟩ := exists_isCompl U
  exact ⟨W, ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hW.inf_eq_bot),
    codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hW.sup_eq_top)⟩⟩

/-- The characteristic of a representation is the sum of those of two complementary
subrepresentations. -/
theorem ch_complement {A : FDRep ℂ (Perm L)} {U W : Subrepresentation A.ρ}
    (h : IsCompl U.toSubmodule W.toSubmodule) : ch A = ch (sub U) + ch (sub W) := by
  let e := Submodule.prodEquivOfIsCompl _ _ h
  apply ch_add
  intro g
  let t := (U.toRepresentation g).prodMap (W.toRepresentation g)
  have he : e.conj t = A.ρ g := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact (map_add (A.ρ g) y.1.val y.2.val).symm
  change LinearMap.trace ℂ _ (A.ρ g) = _
  rw [← he, LinearMap.trace_conj']
  exact LinearMap.trace_prodMap' _ _

variable {A B : FDRep ℂ (Perm L)} (f : Representation.IntertwiningMap A.ρ B.ρ)

/-- A complement of the kernel of an equivariant map has the same characteristic as its image. -/
theorem ch_image {U : Subrepresentation A.ρ}
    (h : IsCompl f.ker.toSubmodule U.toSubmodule) : ch (sub U) = ch (sub f.range) := by
  let r : U.toSubmodule →ₗ[ℂ] f.range.toSubmodule :=
    f.toLinearMap.rangeRestrict.comp U.toSubmodule.subtype
  have hi : Function.Injective r := by
    apply (injective_iff_map_eq_zero r).mpr
    intro x hx
    apply Subtype.ext
    exact Submodule.disjoint_def.mp h.disjoint x.val (show x.val ∈ f.ker.toSubmodule from
      congrArg Subtype.val hx) x.property
  have hs : Function.Surjective r := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp
      (show x ∈ f.ker.toSubmodule ⊔ U.toSubmodule by rw [h.sup_eq_top]; trivial)
    refine ⟨⟨z,hz⟩, Subtype.ext ?_⟩
    change f.toLinearMap z = f.toLinearMap x
    rw [← he, map_add, show f.toLinearMap y = 0 from hy, zero_add]
  let e := LinearEquiv.ofBijective r ⟨hi,hs⟩
  have ht (g : Perm L) : e.conj (U.toRepresentation g) = f.range.toRepresentation g := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact Subtype.ext (Representation.IntertwiningMap.isIntertwining A.ρ B.ρ f g y.val)
  have hc : (sub U).character = (sub f.range).character := by
    funext g
    change LinearMap.trace ℂ _ (U.toRepresentation g) =
      LinearMap.trace ℂ _ (f.range.toRepresentation g)
    rw [← ht, LinearMap.trace_conj']
  exact congrArg frobenius hc

/-- Given a nonzero equivariant map from A to B, there are representations with the same difference
of characteristics in which the first has smaller dimension than A. -/
theorem cancel_image (hf : f ≠ 0) :
    ∃ A' B' : FDRep ℂ (Perm L), ch A - ch B = ch A' - ch B' ∧ finrank ℂ A' < finrank ℂ A := by
  obtain ⟨U,hU⟩ := complement (A := A) f.ker
  obtain ⟨W,hW⟩ := complement (A := B) f.range
  refine ⟨sub f.ker, sub W, ?_, ?_⟩
  · rw [ch_complement hU, ch_complement hW, ch_image f hU]
    abel
  · have hk : f.ker.toSubmodule ≠ ⊤ := fun h => hf
      (Representation.IntertwiningMap.ext (LinearMap.ker_eq_top.mp h))
    exact Submodule.finrank_lt hk

/-- The dimension of the space of equivariant maps from A to B. -/
def mult (A B : FDRep ℂ (Perm L)) :=
  finrank ℂ (Representation.IntertwiningMap A.ρ B.ρ)

/-- The Hall product of two characteristics is the dimension of the space of equivariant maps. -/
theorem hall_mult (A B : FDRep ℂ (Perm L)) :
    hallForm (ch B) (ch A) = (mult A B : ℂ) := by
  let _ : Invertible (Nat.card (Perm L) : ℂ) :=
    invertibleOfNonzero (by rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos.ne')
  rw [hall_ch_ch, ← FDRep.scalar_product_char_eq_finrank_equivariant,
    mult, ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  rfl

omit [Fintype L] in
/-- A representation whose only equivariant endomorphism is zero is the zero space. -/
theorem zero_of_mult_zero (h : mult A A = 0) (x : A) : x = 0 := by
  have he : Representation.IntertwiningMap.id A.ρ = 0 :=
    finrank_zero_iff_forall_zero.mp h _
  exact DFunLike.congr_fun he x

/-- The characteristic of the zero space is zero. -/
theorem ch_zero (A : FDRep ℂ (Perm L)) (h : ∀ x : A, x = 0) : ch A = 0 := by
  have he (g : Perm L) : A.character g = 0 := by
    change LinearMap.trace ℂ _ (A.ρ g) = _
    rw [show A.ρ g = 0 from LinearMap.ext fun x => h _, map_zero]
  simp only [ch, frobenius, he, zero_smul, sum_const_zero, smul_zero]

/-- Every difference of two characteristics is the difference of the characteristics of two
representations with no nonzero equivariant map between them. -/
theorem reduce (A B : FDRep ℂ (Perm L)) :
    ∃ C D : FDRep ℂ (Perm L), ch A - ch B = ch C - ch D ∧ mult C D = 0 := by
  by_cases h : mult A B = 0
  · exact ⟨A,B,rfl,h⟩
  obtain ⟨g, hg⟩ := (finrank_pos_iff_exists_ne_zero (R := ℂ)
    (M := Representation.IntertwiningMap A.ρ B.ρ)).mp (Nat.pos_of_ne_zero h)
  obtain ⟨A',B',he,hd⟩ := cancel_image g hg
  obtain ⟨C,D,hc,hm⟩ := reduce A' B'
  exact ⟨C,D,he.trans hc,hm⟩
termination_by finrank ℂ A

end
end Dolega.Endpoints.Schur
