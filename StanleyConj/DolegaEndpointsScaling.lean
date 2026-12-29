import StanleyConj.DolegaEndpointsHilbert
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Projection

/-!
# The bigrading of a module with a scaling

The plane has the scaling by (q,t). Choose complex values of q and t for which different monomials
have different values. This file shows that the scaling then determines the bigrading in §3 of
`notes/macdonald_cumulants/schur_positivity.md`. If the eigenspaces for the monomials span a module,
they are its bigraded pieces, and the projections onto them commute with every linear map that
commutes with the scaling. The module may have infinite dimension.
-/

namespace Dolega.Endpoints
noncomputable section
open Classical Module

/-- The value of the monomial of bidegree b at the pair z of complex numbers. -/
def weight (z : Fin 2 → ℂ) (b : Bidegree) := b.prod fun i n => z i ^ n

/-- The value of a product of monomials is the product of the values. -/
theorem weight_add (z : Fin 2 → ℂ) (a b : Bidegree) :
    weight z (a + b) = weight z a * weight z b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

/-- The value of the monomial of a shift is the first parameter. -/
theorem weight_horizontal (z : Fin 2 → ℂ) : weight z horizontal = z 0 := by
  unfold weight horizontal
  rw [Finsupp.prod_single_index (by simp), pow_one]

/-- A linear operator whose eigenspaces for the values of the monomials span the module, where
different monomials have different values. -/
structure Scaling (z : Fin 2 → ℂ) (M : Type) [AddCommGroup M] [Module ℂ M] where
  /-- The given linear action of one plane element. -/
  op : End ℂ M
  /-- Distinct bidegrees give distinct eigenvalues. -/
  separates : Function.Injective (weight z)
  /-- The monomial eigenspaces span algebraically. -/
  spans : (⨆ b, op.eigenspace (weight z b)) = ⊤

namespace Scaling

variable {z : Fin 2 → ℂ} {M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (S : Scaling z M)

/-- The piece in bidegree b, which may be zero. -/
abbrev space (b : Bidegree) := S.op.eigenspace (weight z b)

/-- Each piece is a complement of the sum of the other pieces. -/
theorem complement (b) : IsCompl (S.space b) (⨆ a, ⨆ (_ : a ≠ b), S.space a) := by
  refine ⟨S.op.eigenspaces_iSupIndep.comp S.separates b, codisjoint_iff.mpr ?_⟩
  apply top_unique
  rw [← S.spans]
  refine iSup_le fun a => ?_
  by_cases h : a = b
  · subst a; exact le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le a h le_rfl)

/-- The projection onto the piece in bidegree b along the other pieces. -/
def proj (b : Bidegree) : End ℂ M := Submodule.projection _ _ (S.complement b)

/-- The projection has its values in the piece. -/
theorem mem (b) (x) : S.proj b x ∈ S.space b :=
  Submodule.projection_apply_mem _ _

/-- On an element of the piece in bidegree a, the projection to bidegree b is the identity for a = b
and zero otherwise. -/
theorem homogeneous (b) {a x} (h : x ∈ S.space a) :
    S.proj b x = if a = b then x else 0 := by
  split
  · next e => subst a; exact Submodule.projection_apply_of_mem_left _ h
  · next e =>
    exact Submodule.projection_apply_of_mem_right (S.complement b)
      ((le_iSup₂_of_le a e le_rfl : S.space a ≤ ⨆ j, ⨆ (_ : j ≠ b), S.space j) h)

/-- The projections are idempotent. -/
theorem idem (b) (x) : S.proj b (S.proj b x) = S.proj b x := by
  rw [S.homogeneous b (S.mem b x), ite_eq_left rfl]

/-- A property that holds for zero and for the elements of each piece, and that is preserved by
sums, holds for all elements. -/
theorem induction {motive : M → Prop} (x : M)
    (mem : ∀ b, ∀ y ∈ S.space b, motive y) (zero : motive 0)
    (add : ∀ y w, motive y → motive w → motive (y + w)) : motive x :=
  Submodule.iSup_induction S.space (motive := motive) (x := x)
    (by unfold space; rw [S.spans]; trivial) mem zero add

/-- Each element has only finitely many nonzero projections. -/
theorem finite (x : M) : {b | S.proj b x ≠ 0}.Finite := by
  refine S.induction (motive := fun x => {b | S.proj b x ≠ 0}.Finite) x ?_ (by simp) ?_
  · intro a y hy
    exact (Set.finite_singleton a).subset fun b hb => by
      by_contra h
      exact hb (by rw [S.homogeneous b hy, ite_eq_right (Ne.symm h)])
  · intro y w hy hw
    refine (hy.union hw).subset ?_
    intro b
    simp only [Set.mem_ofPred_eq, Set.mem_union, map_add]
    contrapose!
    rintro ⟨e, f⟩
    rw [e, f, add_zero]

/-- A linear map that commutes with the scaling preserves the bidegree. -/
theorem map_mem (T : Scaling z N) (f : M →ₗ[ℂ] N) (hf : ∀ x, T.op (f x) = f (S.op x))
    {b x} (hx : x ∈ S.space b) : f x ∈ T.space b := by
  rw [End.mem_eigenspace_iff, hf, End.mem_eigenspace_iff.mp hx, map_smul]

/-- A linear map that commutes with the scaling commutes with the projections. -/
theorem natural (T : Scaling z N) (f : M →ₗ[ℂ] N) (hf : ∀ x, T.op (f x) = f (S.op x))
    (b) (x) : T.proj b (f x) = f (S.proj b x) := by
  refine S.induction (motive := fun x => T.proj b (f x) = f (S.proj b x)) x ?_ (by simp) ?_
  · intro a y hy
    rw [T.homogeneous b (S.map_mem T f hf hy), S.homogeneous b hy]
    split <;> simp
  · intro y w hy hw
    rw [map_add, map_add, map_add, map_add, hy, hw]

/-- The image of a module with a scaling under a surjective linear map that commutes with the
operators is a module with a scaling. -/
def descend (t : End ℂ N) (f : M →ₗ[ℂ] N) (hs : Function.Surjective f)
    (hf : ∀ x, t (f x) = f (S.op x)) : Scaling z N where
  op := t
  separates := S.separates
  spans := by
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := hs y
    refine S.induction (motive := fun x => f x ∈ ⨆ b, t.eigenspace (weight z b)) x
      ?_ (by simp) ?_
    · intro b y hy
      apply Submodule.mem_iSup_of_mem b
      rw [End.mem_eigenspace_iff, hf, End.mem_eigenspace_iff.mp hy, map_smul]
    · intro y w hy hw
      rw [map_add]
      exact Submodule.add_mem _ hy hw

/-- If the operator multiplies each variable by the first parameter, multiplication by a variable
raises the horizontal degree by one. In horizontal degree zero the projection of a multiple is zero.
-/
theorem shift {σ : Type} [Module (MvPolynomial σ ℂ) M] [IsScalarTower ℂ (MvPolynomial σ ℂ) M]
    (h : ∀ (i : σ) x, S.op ((MvPolynomial.X i : MvPolynomial σ ℂ) • x) =
      z 0 • (MvPolynomial.X i : MvPolynomial σ ℂ) • S.op x)
    (b) (i : σ) (x) :
    S.proj b ((MvPolynomial.X i : MvPolynomial σ ℂ) • x) =
    if horizontal ≤ b then (MvPolynomial.X i : MvPolynomial σ ℂ) • S.proj (b - horizontal) x
    else 0 := by
  refine S.induction (motive := fun x => S.proj b ((MvPolynomial.X i : MvPolynomial σ ℂ) • x) =
    if horizontal ≤ b then (MvPolynomial.X i : MvPolynomial σ ℂ) • S.proj (b - horizontal) x
    else 0) x ?_ (by simp) ?_
  · intro a y hy
    have e : (MvPolynomial.X i : MvPolynomial σ ℂ) • y ∈ S.space (horizontal + a) := by
      rw [End.mem_eigenspace_iff, h, End.mem_eigenspace_iff.mp hy, weight_add,
        weight_horizontal, mul_smul, smul_comm (MvPolynomial.X i : MvPolynomial σ ℂ)]
    rw [S.homogeneous b e, S.homogeneous _ hy]
    by_cases hb : horizontal ≤ b
    · have he : horizontal + a = b ↔ a = b - horizontal := by
        conv_rhs => rw [← add_right_inj (a := horizontal), add_tsub_cancel_of_le hb]
      simp [he, hb, smul_ite]
    · have he : horizontal + a ≠ b := by rintro rfl; exact hb le_self_add
      simp [he, hb]
  · intro y w hy hw
    rw [smul_add, map_add, hy, hw, map_add, smul_add]
    split <;> simp

variable [FiniteDimensional ℂ M]

/-- A finite-dimensional module has only finitely many nonzero pieces. -/
theorem finite_degrees : {b | S.op.HasEigenvalue (weight z b)}.Finite :=
  S.op.finite_hasEigenvalue.preimage S.separates.injOn

/-- The bidegrees of the nonzero pieces of a finite-dimensional module. -/
def degrees : Finset Bidegree := S.finite_degrees.toFinset

/-- The piece in every other bidegree is zero. -/
theorem space_eq_bot {b} (hb : b ∉ S.degrees) : S.space b = ⊥ := by
  by_contra h
  exact hb ((Set.Finite.mem_toFinset _).mpr h)

/-- The operator is the sum of its projections weighted by the values of the monomials. -/
theorem expansion : S.op = ∑ b ∈ S.degrees, weight z b • S.proj b := by
  ext x
  refine S.induction (motive := fun x => S.op x = (∑ b ∈ S.degrees, weight z b • S.proj b) x)
    x ?_ (by simp) ?_
  · intro a y hy
    rw [End.mem_eigenspace_iff.mp hy, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, fun b => S.homogeneous b hy, smul_ite, smul_zero,
      Finset.sum_ite_eq]
    split
    · rfl
    · next ha =>
      rw [S.space_eq_bot ha, Submodule.mem_bot] at hy
      rw [hy, smul_zero]
  · intro y w hy hw
    rw [map_add, map_add, hy, hw]

end Scaling
end
end Dolega.Endpoints
