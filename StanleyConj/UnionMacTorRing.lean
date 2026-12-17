import StanleyConj.UnionMacTorRegular

/-!
# The algebraic representation ring

For a group G with a specified algebra R of regular functions, take the
Grothendieck ring of its finite-dimensional algebraic representations.
The relations encode exact sequences, tensor products and the unit.
No semisimplicity assumption is needed.
-/

open Module MvPolynomial

noncomputable section
namespace UnionCorr.ConeTor

variable {G H : Type} [Group G] [Group H]
  {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

variable {R : Subalgebra ℂ (G → ℂ)} {Q : Subalgebra ℂ (H → ℂ)}

/-- A generator of the algebraic representation ring. -/
structure FinRep (R : Subalgebra ℂ (G → ℂ)) where
  space : Type
  [add : AddCommGroup space]
  [module : Module ℂ space]
  [finite : Module.Finite ℂ space]
  act : Action G space
  regular : Algebraic R act

attribute [instance] FinRep.add FinRep.module FinRep.finite

/-- Bundle a finite-dimensional algebraic representation. -/
def Algebraic.bundle {a : Action G V} (ha : Algebraic R a) [Module.Finite ℂ V] : FinRep R :=
  { space := V, act := a, regular := ha }

/-- Pullback on the generators of the algebraic representation ring. -/
def FinRep.pull {f : H →* G} (hf : RegularHom R Q f) (a : FinRep R) : FinRep Q :=
  (a.regular.pull hf).bundle

/-- Defining relations for the Grothendieck ring of finite-dimensional
complex representations. In the additive relation i and p are the two
maps of a short exact sequence. -/
inductive Relation (R : Subalgebra ℂ (G → ℂ)) : MvPolynomial (FinRep R) ℤ → Prop
  | exactSeq (a b c : FinRep R) (i : a.space →ₗ[ℂ] b.space) (p : b.space →ₗ[ℂ] c.space)
      (hi : Function.Injective i) (he : i.range = p.ker) (hp : Function.Surjective p)
      (ei : Intertwines a.act b.act i) (ep : Intertwines b.act c.act p) :
      Relation R (X b - (X a + X c))
  | tensor (a b : FinRep R) :
      Relation R (X (a.regular.tensor b.regular).bundle - X a * X b)
  | unit : Relation R (X (algebraic_one R).bundle - 1)

/-- The ideal of short exact sequence, tensor product and unit relations. -/
def relations (R : Subalgebra ℂ (G → ℂ)) : Ideal (MvPolynomial (FinRep R) ℤ) :=
  Ideal.span {p | Relation R p}

/-- The algebraic representation ring of G for the given regular functions. -/
abbrev RepRing (R : Subalgebra ℂ (G → ℂ)) := MvPolynomial (FinRep R) ℤ ⧸ relations R

/-- The class of a finite-dimensional algebraic representation. -/
def Algebraic.cls {a : Action G V} (ha : Algebraic R a) [Module.Finite ℂ V] : RepRing R :=
  Ideal.Quotient.mk (relations R) (X ha.bundle)

/-- Short exact sequences give additive relations in the representation ring. -/
theorem cls_exact [Module.Finite ℂ V] [Module.Finite ℂ U] [Module.Finite ℂ W]
    {a : Action G V} {b : Action G U} {c : Action G W}
    (ha : Algebraic R a) (hb : Algebraic R b) (hc : Algebraic R c)
    (i : V →ₗ[ℂ] U) (p : U →ₗ[ℂ] W) (hi : Function.Injective i)
    (he : i.range = p.ker) (hp : Function.Surjective p)
    (ei : Intertwines a b i) (ep : Intertwines b c p) :
    hb.cls = ha.cls + hc.cls := by
  unfold Algebraic.cls
  rw [← map_add, Ideal.Quotient.eq]
  exact Ideal.subset_span (Relation.exactSeq ha.bundle hb.bundle hc.bundle i p hi he hp ei ep)

/-- Tensoring two representations gives the product of their classes. -/
theorem cls_tensor [Module.Finite ℂ V] [Module.Finite ℂ U] {a : Action G V} {b : Action G U}
    (ha : Algebraic R a) (hb : Algebraic R b) :
    (ha.tensor hb).cls = ha.cls * hb.cls := by
  unfold Algebraic.cls
  rw [← map_mul, Ideal.Quotient.eq]
  exact Ideal.subset_span (Relation.tensor ha.bundle hb.bundle)

/-- Restriction along a regular group homomorphism preserves the exact,
tensor product and unit relations. -/
def restrict {f : H →* G} (hf : RegularHom R Q f) : RepRing R →+* RepRing Q := by
  let r := (rename (FinRep.pull hf) : MvPolynomial (FinRep R) ℤ →ₐ[ℤ] _)
  refine Ideal.Quotient.lift _ ((Ideal.Quotient.mk (relations Q)).comp r.toRingHom) ?_
  change relations R ≤ RingHom.ker _
  refine Ideal.span_le.mpr ?_
  intro p hp
  change Ideal.Quotient.mk (relations Q) (r p) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.subset_span
  change Relation Q (rename (FinRep.pull hf) p)
  cases hp with
  | exactSeq a b c i p hi he hp ei ep =>
    rw [map_sub, map_add, rename_X, rename_X, rename_X]
    exact .exactSeq _ _ _ i p hi he hp (fun g x => ei (f g) x) (fun g x => ep (f g) x)
  | tensor a b =>
    rw [map_sub, map_mul, rename_X, rename_X, rename_X]
    exact .tensor (FinRep.pull hf a) (FinRep.pull hf b)
  | unit =>
    rw [map_sub, map_one, rename_X]
    exact .unit

/-- On generators, restriction is the class of the pulled-back action. -/
theorem restrict_cls {f : H →* G} (hf : RegularHom R Q f) {a : Action G V}
    (ha : Algebraic R a) [Module.Finite ℂ V] :
    restrict hf ha.cls = (ha.pull hf).cls := by
  unfold Algebraic.cls restrict
  rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe]
  simp only [AlgHom.coe_toRingHom, rename_X]
  rfl

end UnionCorr.ConeTor
