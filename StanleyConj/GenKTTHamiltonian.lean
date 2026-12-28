import StanleyConj.GenKTTQuadrics
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The Hamiltonian correction on the two factors in Geometric KTT

**Source.** *The correction in Geometric KTT and the equivariant Macdonald coefficient*,
`notes/geometric_ktt/gktt_weights.md`, §§3–4, (4) and (6), 27 December 2026.

Let `W = W_A × W_B` be the symplectic quotient of the tangent space at the disjoint point. The
parent gives a vertical generator on W by transport along the collision, and the two factors give
another. By the argument before (6) their difference is the Hamiltonian field of a quadric in the
ideal of the product cone. Here this Hamiltonian identity and the membership of the quadric are
hypotheses. We prove that the transported generator then preserves both factors, and that the
corrections on the factors are Hamiltonian for the restrictions of the quadric. The forms on the
factors are symplectic in the application. The proof only needs them to be nondegenerate.

The weight filtration is defined here by sums of eigenspaces. Its identification with the filtration
(4), by orders along the collision, is a separate geometric step in §3 and is not proved in Lean.
The proof of Geometric KTT in `GenKTTTheorem` and `GenKTTAmbientTheorem` does not use this module.
-/

open MvPolynomial

namespace UnionCorr.KTT

noncomputable section

section Product

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B]

/-- The orthogonal sum of the bilinear forms `ωA` on `A` and `ωB` on `B`, as a bilinear form on
`A × B`. -/
def prodBilinForm (ωA : LinearMap.BilinForm ℂ A) (ωB : LinearMap.BilinForm ℂ B) :
    LinearMap.BilinForm ℂ (A × B) :=
  ωA.comp (LinearMap.fst ℂ A B) (LinearMap.fst ℂ A B) +
    ωB.comp (LinearMap.snd ℂ A B) (LinearMap.snd ℂ A B)

/-- The value of the orthogonal sum at `x` and `y` is the sum of the values of `ωA` and `ωB` at
their components. -/
theorem prodBilinForm_apply (ωA : LinearMap.BilinForm ℂ A) (ωB : LinearMap.BilinForm ℂ B)
    (x y : A × B) :
    prodBilinForm ωA ωB x y = ωA x.1 y.1 + ωB x.2 y.2 := rfl

end Product

section Hamiltonian

variable {σ τ : Type*} {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}
  {Q : MvPolynomial (σ ⊕ τ) ℂ}

/-- Let `I` and `J` be ideals that are homogeneous for the total degree and have no elements with
terms of degree less than two. Let `Q` be a homogeneous quadric in the ideal of the product. Then
the polarization of `Q` is the sum of the polarizations of its restrictions to the two factors. The
polarization is `polar Q x y = Q(x+y) - Q(x) - Q(y)`, and `Sum.elim` combines the coordinates of the
two components of a vector. -/
theorem prodIdeal_quadric_polar_split (hI : Window.IsConeIdeal I) (hJ : Window.IsConeIdeal J)
    (hI₂ : I ≤ degGe 2) (hJ₂ : J ≤ degGe 2) (hQ : Q ∈ prodIdeal I J)
    (dQ : Q.IsHomogeneous 2) (x y : (σ → ℂ) × (τ → ℂ)) :
    QuadraticMap.polar (fun z => eval (Sum.elim z.1 z.2) Q) x y =
      QuadraticMap.polar (fun a => eval a (restrictInl Q)) x.1 y.1 +
      QuadraticMap.polar (fun b => eval b (restrictInr Q)) x.2 y.2 := by
  have eq := (prodIdeal_quadric_split hI hJ hI₂ hJ₂ hQ dQ).1
  have val : (fun z : (σ → ℂ) × (τ → ℂ) => eval (Sum.elim z.1 z.2) Q) =
      (fun z => eval z.1 (restrictInl Q)) + (fun z => eval z.2 (restrictInr Q)) := by
    funext z
    simpa only [Pi.add_apply, map_add, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr] using
      congrArg (eval (Sum.elim z.1 z.2)) eq
  rw [val, QuadraticMap.polar_add]
  rfl

/-- **The splitting in (6), given the Hamiltonian identity.** Let `D` be an endomorphism of the
product of two spaces, and let `EA` and `EB` be endomorphisms of the factors. Suppose that
`D - EA.prodMap EB` is Hamiltonian for a quadric `Q`. This means that the orthogonal sum of the two
forms, at `(D - EA.prodMap EB) x` and `y`, is the polarization of `Q` at `x` and `y`. Suppose also
that `Q` lies in the ideal of the product of two cones without linear equations, and that the forms
on the factors are nondegenerate. Then `D` is the product of endomorphisms `DA` and `DB` of the
factors, and the corrections `DA - EA` and `DB - EB` are Hamiltonian for `restrictInl Q` and
`restrictInr Q`.

In (6), `D` is the vertical generator transported from the parent, and `EA` and `EB` are the centred
vertical generators of the factors. The restrictions of `Q` lie in `I` and `J` and are homogeneous
of degree two by `prodIdeal_quadric_split`. They have the horizontal weight of `Q` by
`isWeightedHomogeneous_restrict`. -/
theorem prodIdeal_quadric_hamiltonian_split
    (hI : Window.IsConeIdeal I) (hJ : Window.IsConeIdeal J)
    (hI₂ : I ≤ degGe 2) (hJ₂ : J ≤ degGe 2) (hQ : Q ∈ prodIdeal I J)
    (dQ : Q.IsHomogeneous 2)
    {ωA : LinearMap.BilinForm ℂ (σ → ℂ)} {ωB : LinearMap.BilinForm ℂ (τ → ℂ)}
    (hA : ωA.Nondegenerate) (hB : ωB.Nondegenerate)
    {D : Module.End ℂ ((σ → ℂ) × (τ → ℂ))}
    {EA : Module.End ℂ (σ → ℂ)} {EB : Module.End ℂ (τ → ℂ)}
    (hD : ∀ x y, prodBilinForm ωA ωB ((D - EA.prodMap EB) x) y =
      QuadraticMap.polar (fun z => eval (Sum.elim z.1 z.2) Q) x y) :
    ∃ (DA : Module.End ℂ (σ → ℂ)) (DB : Module.End ℂ (τ → ℂ)),
      D = DA.prodMap DB ∧
      D = EA.prodMap EB + (DA - EA).prodMap (DB - EB) ∧
      (∀ x y, ωA ((DA - EA) x) y = QuadraticMap.polar (fun z => eval z (restrictInl Q)) x y) ∧
      (∀ x y, ωB ((DB - EB) x) y = QuadraticMap.polar (fun z => eval z (restrictInr Q)) x y) := by
  obtain ⟨_, _, df, _, dg⟩ := prodIdeal_quadric_split hI hJ hI₂ hJ₂ hQ dQ
  have hf₀ := StairTC.constantCoeff_eq_zero_of_isWeightedHomogeneous df (by decide)
  have hg₀ := StairTC.constantCoeff_eq_zero_of_isWeightedHomogeneous dg (by decide)
  have pair := fun x y => (hD x y).trans (prodIdeal_quadric_polar_split hI hJ hI₂ hJ₂ hQ dQ x y)
  have left (x : (σ → ℂ) × (τ → ℂ)) (y : σ → ℂ) :
      ωA ((D x).1 - EA x.1) y = QuadraticMap.polar (fun z => eval z (restrictInl Q)) x.1 y := by
    simpa only [prodBilinForm_apply, LinearMap.sub_apply, LinearMap.prodMap_apply,
      Prod.fst_sub, map_zero, add_zero, QuadraticMap.polar, eval_zero, hg₀, sub_self, sub_zero]
      using pair x (y, 0)
  have right (x : (σ → ℂ) × (τ → ℂ)) (y : τ → ℂ) :
      ωB ((D x).2 - EB x.2) y = QuadraticMap.polar (fun z => eval z (restrictInr Q)) x.2 y := by
    simpa only [prodBilinForm_apply, LinearMap.sub_apply, LinearMap.prodMap_apply,
      Prod.snd_sub, map_zero, zero_add, add_zero, QuadraticMap.polar, eval_zero, hf₀, sub_self,
      sub_zero] using pair x (0, y)
  let DA : Module.End ℂ (σ → ℂ) := (LinearMap.fst ℂ _ _).comp (D.comp (LinearMap.inl ℂ _ _))
  let DB : Module.End ℂ (τ → ℂ) := (LinearMap.snd ℂ _ _).comp (D.comp (LinearMap.inr ℂ _ _))
  have hd : D = DA.prodMap DB := by
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · apply (sub_left_inj (a := EA x.1)).mp
      apply LinearMap.ker_eq_bot.mp hA.ker_eq_bot
      exact LinearMap.ext fun y => (left x y).trans (left (x.1, 0) y).symm
    · apply (sub_left_inj (a := EB x.2)).mp
      apply LinearMap.ker_eq_bot.mp hB.ker_eq_bot
      exact LinearMap.ext fun y => (right x y).trans (right (0, x.2) y).symm
  refine ⟨DA, DB, hd, ?_, fun x y => left (x, 0) y, fun x y => right (0, x) y⟩
  rw [hd]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply, LinearMap.prodMap_apply, LinearMap.sub_apply, Prod.mk_add_mk,
    add_sub_cancel]

end Hamiltonian

section Weights

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B]

/-- The eigenspace of `DA.prodMap DB` for `μ` is the product of the eigenspaces of `DA` and `DB` for
`μ`. -/
theorem eigenspace_prodMap (DA : Module.End ℂ A) (DB : Module.End ℂ B) (μ : ℂ) :
    Module.End.eigenspace (DA.prodMap DB) μ = (DA.eigenspace μ).prod (DB.eigenspace μ) := by
  apply Submodule.ext
  rintro ⟨a, b⟩
  simp only [Submodule.mem_prod, Module.End.mem_eigenspace_iff, LinearMap.prodMap_apply,
    Prod.smul_mk, Prod.mk.injEq]

/-- For any family of numbers `μ i`, finite or infinite, the sum of the eigenspaces of
`DA.prodMap DB` for the `μ i` is the product of the corresponding sums for `DA` and `DB`. The
endomorphisms need not be diagonalizable. -/
theorem iSup_eigenspace_prodMap (DA : Module.End ℂ A) (DB : Module.End ℂ B)
    {ι : Type*} (μ : ι → ℂ) :
    (⨆ i, Module.End.eigenspace (DA.prodMap DB) (μ i)) =
      (⨆ i, DA.eigenspace (μ i)).prod (⨆ i, DB.eigenspace (μ i)) := by
  simp only [eigenspace_prodMap, LinearMap.prod_eq_sup_map, Submodule.map_iSup, iSup_sup_eq]

/-- The sum of the eigenspaces of `D` for the integers at least `k`. In §4 the generator of a
character `z ↦ z ^ n` is normalized to have eigenvalue `n`. With this normalization the subspace is
the sum of the weight spaces of weight at least `k`, as in §3. -/
def weightFiltration (D : Module.End ℂ A) (k : ℤ) : Submodule ℂ A :=
  ⨆ n : Set.Ici k, D.eigenspace (n.val : ℂ)

/-- The filtration is descending, like (4): a larger cutoff gives a smaller subspace. -/
theorem weightFiltration_antitone (D : Module.End ℂ A) : Antitone (weightFiltration D) := by
  intro k l hkl
  unfold weightFiltration
  refine iSup_le fun n => ?_
  exact le_iSup (fun m : Set.Ici k => D.eigenspace (m.val : ℂ)) ⟨n.val, hkl.trans n.property⟩

/-- Each step of the weight filtration of `DA.prodMap DB` is the product of the steps for `DA` and
`DB` with the same cutoff. By the splitting in (6) this applies to the generator transported from
the parent. -/
theorem weightFiltration_prodMap (DA : Module.End ℂ A) (DB : Module.End ℂ B) (k : ℤ) :
    weightFiltration (DA.prodMap DB) k =
      (weightFiltration DA k).prod (weightFiltration DB k) :=
  iSup_eigenspace_prodMap DA DB (fun n : Set.Ici k => (n.val : ℂ))

end Weights

end

end UnionCorr.KTT
