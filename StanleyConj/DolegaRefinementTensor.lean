import StanleyConj.DolegaRefinementLocalization
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Tensor products over the blocks of an allocation

Each term of (3) in `notes/macdonald_cumulants/schur_positivity.md` is a tensor product, over the
ring of shifts, of one algebra for every block. This file writes the tensor product as a quotient of
the polynomial ring in all labelled coordinates, and shows that it is finite and flat when the
factors are.
-/

open MvPolynomial PiTensorProduct
open scoped TensorProduct Classical

namespace Dolega.Refinement
noncomputable section

variable {I L S B : Type*} [CommRing S]

/-- Flatness of the tensor product of any finite family of flat modules.
Splitting off a singleton reduces to binary tensor products. -/
theorem tensor_flat [Finite B] (A : B → Type*) [∀ b, AddCommGroup (A b)]
    [∀ b, Module S (A b)] [∀ b, Module.Flat S (A b)] :
    Module.Flat S (⨂[S] b, A b) := by
  induction B using Finite.induction_empty_option with
  | of_equiv e ih =>
    let := ih (fun i => A (e i))
    exact Module.Flat.of_linearEquiv (reindex S A e.symm)
  | h_empty => exact Module.Flat.of_linearEquiv (isEmptyEquiv _)
  | @h_option D _ ih =>
    let e : Option D ≃ D ⊕ Unit := Equiv.optionEquivSumPUnit D
    let F := fun i => A (e.symm i)
    let := ih (fun i => F (.inl i))
    have : Module.Flat S (⨂[S] i, F (.inr i)) :=
      Module.Flat.of_linearEquiv (subsingletonEquiv ())
    exact Module.Flat.of_linearEquiv ((reindex S A e).trans (tmulEquivDep S F).symm)

/-- Each block receives the ideal of its own ordered labels. -/
abbrev Blocks (S : Type*) [CommRing S] (b : L → B) :=
  ∀ i, Ideal (Plane S {l // b l = i})

variable {b : L → B} (F : Blocks S b)

/-- One tensor product in (3), with the given labelled quotient algebras. -/
abbrev Tensor := ⨂[S] i, (Plane S {l // b l = i} ⧸ F i)

/-- The coordinate of a label in the factor of its block, tensored with 1 in the other factors. -/
def coordinate (v : L × Fin 2) : Tensor F :=
  singleAlgHom (R := S) (A := fun i => Plane S {l // b l = i} ⧸ F i) (b v.1)
    (Ideal.Quotient.mk (F (b v.1)) (X (⟨v.1, rfl⟩, v.2)))

/-- The inclusion at any specified block index agrees with the global
coordinate when the label lies in the block. -/
theorem coordinate_block (i : B) (v : {l // b l = i} × Fin 2) :
    coordinate F (v.1.val, v.2) =
      singleAlgHom (R := S) (A := fun j => Plane S {l // b l = j} ⧸ F j) i
        (Ideal.Quotient.mk (F i) (X v)) := by
  obtain ⟨⟨l, rfl⟩, k⟩ := v
  rfl

/-- Evaluating a polynomial in one block in the tensor algebra is the
same as including the class of that polynomial in the factor. -/
theorem coordinate_rename (i : B) (p : Plane S {l // b l = i}) :
    aeval (R := S) (coordinate F) (rename (fun v => (v.1.val, v.2)) p) =
      singleAlgHom (R := S) (A := fun j => Plane S {l // b l = j} ⧸ F j) i
        (Ideal.Quotient.mk (F i) p) := by
  let t := singleAlgHom (R := S) (A := fun j => Plane S {l // b l = j} ⧸ F j) i
  let f : Plane S {l // b l = i} →ₐ[S] Plane S L := rename (fun v => (v.1.val, v.2))
  have e : (aeval (coordinate F)).comp f = t.comp (Ideal.Quotient.mkₐ S (F i)) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, show f (X v) = X (v.1.val, v.2) from rename_X _ _, aeval_X]
    exact coordinate_block F i v
  exact DFunLike.congr_fun e p

variable [Finite B]

/-- The labelled coordinates generate the tensor product as an algebra. An empty tensor product is
included. -/
theorem coordinate_surjective : Function.Surjective (aeval (R := S) (coordinate F)) := by
  let := Fintype.ofFinite B
  intro y
  induction y using PiTensorProduct.induction_on with
  | add x y hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, map_add _ _ _⟩
  | smul_tprod r f =>
    choose p hp using fun i => Ideal.Quotient.mk_surjective (f i)
    refine ⟨r • ∏ i, rename (fun v => (v.1.val, v.2)) (p i), ?_⟩
    rw [map_smul]
    congr 1
    calc
      _ = ∏ i, aeval (R := S) (coordinate F) (rename (fun v => (v.1.val, v.2)) (p i)) := by
        induction (Finset.univ : Finset B) using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty, Finset.prod_empty]
          exact (aeval (R := S) (coordinate F)).map_one'
        | @insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, ih]
      _ = ∏ i, tprod S (Pi.mulSingle i (f i)) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [coordinate_rename, hp]
        rfl
      _ = _ := by rw [← tprod_prod, Finset.univ_prod_mulSingle]

/-- The ideal of relations between the labelled coordinates in the tensor product. -/
def tensorIdeal : Ideal (Plane S L) := RingHom.ker (aeval (R := S) (coordinate F))

/-- The quotient of the polynomial ring by these relations is the tensor product. -/
def tensorEquiv : (Plane S L ⧸ tensorIdeal F) ≃ₐ[S] Tensor F :=
  Ideal.quotientKerAlgEquivOfSurjective (coordinate_surjective F)

/-- The identification preserves the class of every polynomial. -/
theorem tensorEquiv_mk (p : Plane S L) :
    tensorEquiv F (Ideal.Quotient.mk (tensorIdeal F) p) = aeval (coordinate F) p :=
  Ideal.quotientKerAlgEquivOfSurjective_mk (coordinate_surjective F) p

/-- A tensor product of flat blocks has a flat quotient presentation. -/
theorem tensorIdeal_flat [∀ i, Module.Flat S (Plane S {l // b l = i} ⧸ F i)] :
    Module.Flat S (Plane S L ⧸ tensorIdeal F) := by
  have : Module.Flat S (Tensor F) := tensor_flat _
  exact Module.Flat.of_linearEquiv (tensorEquiv F).toLinearEquiv

/-- Finite blocks give a finite quotient presentation. -/
theorem tensorIdeal_finite [∀ i, Module.Finite S (Plane S {l // b l = i} ⧸ F i)] :
    Module.Finite S (Plane S L ⧸ tensorIdeal F) :=
  Module.Finite.equiv (tensorEquiv F).symm.toLinearEquiv

variable {c : L → I} {π : Setoid I}

/-- One quotient in the common labelled polynomial ring per allocation. -/
def tensorIdeals (G : ∀ a : Allocation c π, Blocks S a.val) : Ideals S c π :=
  fun a => tensorIdeal (G a)

/-- The product of tensor products in (3) is a product of quotients by
the defining ideals in the same labelled plane. -/
def productEquiv [Finite I] (G : ∀ a : Allocation c π, Blocks S a.val) :
    Product (tensorIdeals G) ≃ₐ[S] ∀ a, Tensor (G a) :=
  AlgEquiv.piCongrRight fun a => tensorEquiv (G a)

/-- A finite product of flat allocation algebras is flat. -/
theorem product_flat [Finite L] (J : Ideals S c π)
    [∀ a, Module.Flat S (Plane S L ⧸ J a)] : Module.Flat S (Product J) := by
  let := Fintype.ofFinite (Allocation c π)
  exact Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := S)
    (M := fun a => Plane S L ⧸ J a)).symm

/-- A finite product of finite allocation algebras is finite. -/
theorem product_finite [Finite L] (J : Ideals S c π)
    [∀ a, Module.Finite S (Plane S L ⧸ J a)] : Module.Finite S (Product J) := by
  let := Fintype.ofFinite (Allocation c π)
  unfold Product
  infer_instance

/-- If the ideal of each block contains a power of x_l − uᵢ for each of its labels, then `Supported`
holds for the tensor product. -/
theorem supported_tensor (G : Blocks S c) (u : I → S)
    (hu : ∀ i (l : {l // c l = i}), ∃ n : ℕ,
      (X (l, (0 : Fin 2)) - C (u i)) ^ n ∈ G i) :
    Supported u c (coordinate G) := by
  intro l
  obtain ⟨n, hn⟩ := hu (c l) ⟨l, rfl⟩
  let f := singleAlgHom (R := S) (A := fun i => Plane S {l // c l = i} ⧸ G i) (c l)
  let g := f.comp (Ideal.Quotient.mkₐ S (G (c l)))
  have he : g ((X (⟨l, rfl⟩, (0 : Fin 2)) - C (u (c l))) ^ n) = 0 :=
    (congrArg f (Ideal.Quotient.eq_zero_iff_mem.mpr hn)).trans (map_zero f)
  rw [map_pow, map_sub, show g (C (u (c l))) = _ from g.commutes (u (c l))] at he
  exact ⟨n, he⟩

end
end Dolega.Refinement
