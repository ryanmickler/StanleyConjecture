import StanleyConj.UnionKernelEulerTrace
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Regular actions on complex vector spaces

We use right representations of groups of complex points. Substitution by
a matrix g followed by substitution by h is substitution by gh. This keeps
the coordinate characters of `MonSymm.coordinateCharacter`. Inversion
converts right representations into left representations.

A regular vector-valued function is a finite sum of fixed vectors with
regular scalar coefficients. For finite-dimensional spaces this says that
the matrix entries in a basis are regular. The same definition works on
the coordinate algebra and the Koszul terms.
-/

open Module MvPolynomial

noncomputable section
namespace UnionCorr.ConeTor

variable {G H : Type} [Group G] [Group H]
  {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

/-- A right complex representation. This convention applies both to the
infinite-dimensional Koszul terms and to their finite-dimensional homology. -/
structure Action (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V] where
  op : G → Module.End ℂ V
  one : ∀ x, op 1 x = x
  mul : ∀ g h x, op (g * h) x = op h (op g x)

namespace Action

/-- Pull back a representation by a group homomorphism. -/
def pull (a : Action G V) (f : H →* G) : Action H V where
  op h := a.op (f h)
  one x := by rw [map_one, a.one]
  mul g h x := by rw [map_mul, a.mul]

/-- Restrict the operators to an invariant subspace. -/
def sub (a : Action G V) (P : Submodule ℂ V) (h : ∀ g x, x ∈ P → a.op g x ∈ P) :
    Action G P where
  op g := (a.op g).restrict (h g · ·)
  one x := Subtype.ext (a.one x)
  mul g k x := Subtype.ext (a.mul g k x)

/-- Induce the operators on a quotient by an invariant subspace. -/
def quot (a : Action G V) (P : Submodule ℂ V) (h : ∀ g x, x ∈ P → a.op g x ∈ P) :
    Action G (V ⧸ P) where
  op g := P.mapQ P (a.op g) (fun {x} hx => h g x hx)
  one y := by
    obtain ⟨x, rfl⟩ := P.mkQ_surjective y
    exact congrArg P.mkQ (a.one x)
  mul g k y := by
    obtain ⟨x, rfl⟩ := P.mkQ_surjective y
    exact congrArg P.mkQ (a.mul g k x)

/-- A one-dimensional representation of a given character. -/
def line (χ : G →* ℂ) : Action G ℂ where
  op g := LinearMap.mulLeft ℂ (χ g)
  one x := by simp
  mul g h x := by simp [mul_left_comm]

/-- Diagonal action on the tensor product of two representations. -/
def tensor (a : Action G V) (b : Action G U) : Action G (TensorProduct ℂ V U) where
  op g := TensorProduct.map (a.op g) (b.op g)
  one x := by
    rw [show a.op 1 = LinearMap.id from LinearMap.ext a.one,
      show b.op 1 = LinearMap.id from LinearMap.ext b.one, TensorProduct.map_id]
    rfl
  mul g h x := by
    rw [show a.op (g*h) = (a.op h).comp (a.op g) from LinearMap.ext (a.mul g h),
      show b.op (g*h) = (b.op h).comp (b.op g) from LinearMap.ext (b.mul g h),
      TensorProduct.map_comp]
    rfl

end Action

/-- Equivariance of a linear map for the two indicated actions. -/
def Intertwines (a : Action G V) (b : Action G U) (f : V →ₗ[ℂ] U) : Prop :=
  ∀ g x, b.op g (f x) = f (a.op g x)


variable (R : Subalgebra ℂ (G → ℂ))

/-- Vector-valued regular functions. The scalar functions in R are the
chosen regular functions on the group. Each expression uses finitely many vectors. -/
inductive Regular : (G → V) → Prop
  | const (v : V) : Regular (fun _ => v)
  | add {x y : G → V} (hx : Regular x) (hy : Regular y) : Regular (fun g => x g + y g)
  | smul {c : G → ℂ} (hc : c ∈ R) {x : G → V} (hx : Regular x) :
      Regular (fun g => c g • x g)

/-- Regularity of every orbit map. On finite-dimensional spaces this is
the rationality condition for an algebraic representation. -/
def Algebraic (a : Action G V) : Prop := ∀ v, Regular R (fun g => a.op g v)

variable {R}

omit [Group G] in
/-- A fixed linear map preserves regular functions. -/
theorem Regular.map {x : G → V} (hx : Regular R x) (f : V →ₗ[ℂ] U) :
    Regular R (fun g => f (x g)) := by
  induction hx with
  | const v => exact .const _
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik
  | smul hc _ ih => simp only [map_smul]; exact .smul hc ih

omit [Group G] in
/-- A finite sum of regular vector-valued functions is regular. -/
theorem regular_sum {ι : Type} (s : Finset ι) (f : ι → G → V)
    (hf : ∀ i, Regular R (f i)) : Regular R (fun g => ∑ i ∈ s, f i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s h ih => simp only [Finset.sum_insert h]; exact (hf i).add ih

omit [Group G] in
/-- Applying a fixed bilinear map pointwise preserves regularity. -/
theorem Regular.bilinear {x : G → V} {y : G → U} (hx : Regular R x)
    (hy : Regular R y) (f : V →ₗ[ℂ] U →ₗ[ℂ] W) :
    Regular R (fun g => f (x g) (y g)) := by
  induction hx with
  | const v => exact hy.map (f v)
  | add _ _ ih ik => simp only [map_add, LinearMap.add_apply]; exact ih.add ik
  | smul hc _ ih => simp only [map_smul, LinearMap.smul_apply]; exact .smul hc ih

/-- Subrepresentations of algebraic representations are algebraic.
A vector-space retraction suffices to recover the orbit functions. -/
theorem Algebraic.of_injective {a : Action G V} {b : Action G U} (hb : Algebraic R b)
    (f : V →ₗ[ℂ] U) (hi : Function.Injective f) (he : Intertwines a b f) : Algebraic R a := by
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hi)
  intro v
  have h := (hb (f v)).map l
  unfold Intertwines at he
  have el (x : V) : l (f x) = x := LinearMap.congr_fun hl x
  simp only [he, el] at h
  exact h

/-- Quotient representations of algebraic representations are algebraic. -/
theorem Algebraic.of_surjective {a : Action G V} {b : Action G U} (ha : Algebraic R a)
    (f : V →ₗ[ℂ] U) (hs : Function.Surjective f) (he : Intertwines a b f) : Algebraic R b := by
  intro v
  obtain ⟨x, rfl⟩ := hs v
  unfold Intertwines at he
  simp only [he]
  exact (ha x).map f

/-- The diagonal tensor product of two algebraic representations is algebraic. -/
theorem Algebraic.tensor {a : Action G V} {b : Action G U} (ha : Algebraic R a)
    (hb : Algebraic R b) : Algebraic R (a.tensor b) := by
  intro v
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact .const _
  | add x y ih ik => simp only [map_add]; exact ih.add ik
  | tmul x y =>
    simp only [Action.tensor, TensorProduct.map_tmul]
    exact (ha x).bilinear (hb y) (TensorProduct.mk ℂ V U)

/-- The trivial representation is algebraic. -/
theorem algebraic_one (R : Subalgebra ℂ (G → ℂ)) : Algebraic R (Action.line 1) := by
  intro v
  simp [Action.line]
  exact .const _

/-- A group homomorphism along which regular functions pull back to regular
functions. The codomain has regular functions R and the domain has functions Q. -/
def RegularHom (R : Subalgebra ℂ (G → ℂ)) (Q : Subalgebra ℂ (H → ℂ)) (f : H →* G) :=
  ∀ c ∈ R, c ∘ f ∈ Q

/-- Restriction along a regular homomorphism preserves algebraicity. -/
theorem Algebraic.pull {a : Action G V} (ha : Algebraic R a)
    {Q : Subalgebra ℂ (H → ℂ)} {f : H →* G} (hf : RegularHom R Q f) :
    Algebraic Q (a.pull f) := by
  have aux (x : G → V) (h : Regular R x) : Regular Q (x ∘ f) := by
    induction h with
    | const v => exact .const _
    | add _ _ ih ik => exact ih.add ik
    | smul hc _ ih => exact .smul (hf _ hc) ih
  exact fun v => aux _ (ha v)

end UnionCorr.ConeTor
