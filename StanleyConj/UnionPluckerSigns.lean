import StanleyConj.UnionPluckerDescent

/-!
# The sign of a permutation of the labels

This is the first part of step 3 of the proof in `notes/grojnowski_union/grassmannian_section.md`. A
permutation of the labels multiplies the alternation of an ordered algebra by its sign
(`familyAlternant_relabel`). A permutation that preserves the two blocks multiplies the functional
`inputAlternant` by the same sign (`inputAlternant_rename`). So an element that represents
`inputAlternant` on the ordered output can be averaged over these permutations. All statements hold
over algebras with nilpotent elements.
-/

open MvPolynomial
namespace UnionCorr.Plucker
open Isospectral
noncomputable section
set_option maxHeartbeats 800000

variable {S : Type} [CommRing S] [Algebra ℂ S] {lam μ ν : YoungDiagram}
  (p : ChartRing lam →ₐ[ℂ] S) (u : ChartRing μ →ₐ[ℂ] S) (v : ChartRing ν →ₐ[ℂ] S)
  (h0 : (0, 0) ∈ lam.cells) (hμ : (0, 0) ∈ μ.cells) (hν : (0, 0) ∈ ν.cells)

local notation "Y" => Cell μ ⊕ Cell ν
local notation "I" => orderedSpectrumFibreIdeal lam (Y) p
local notation "J" => orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) u v
local notation "D" => MvPolynomial ((Y) × Fin 2) S
local notation "A" => (D ⧸ I)

/-- Permuting a list of polynomials permutes the columns of their coordinate matrix and multiplies
its determinant by the sign of the permutation. -/
theorem planeColumns_perm (g : Equiv.Perm (Cell lam))
    (w : Cell lam → MvPolynomial (Fin 2) S) :
    (planeColumns p (fun i => w (g.symm i))).det =
      (orderedSign S g : S) * (planeColumns p w).det := by
  change ((planeColumns p w).submatrix id g.symm).det = _
  rw [Matrix.det_permute', Equiv.Perm.sign_symm]
  rfl

/-- A permutation of the labels multiplies the alternation on the ordered algebra by its sign. It
suffices to check this on labelled products. -/
theorem familyAlternant_relabel (g : Equiv.Perm (Cell lam))
    (x : MvPolynomial (Cell lam × Fin 2) S ⧸ orderedSpectrumFibreIdeal lam (Cell lam) p) :
    familyAlternant p h0 (orderedSpectrumFibreRelabel g p x) =
      (orderedSign S g : S) * familyAlternant p h0 x := by
  let q := (Ideal.Quotient.mkₐ S (orderedSpectrumFibreIdeal lam (Cell lam) p)).toLinearMap
  let L := (familyAlternant p h0).comp ((orderedSpectrumFibreRelabel g p).toLinearMap.comp q)
  let K := (orderedSign S g : S) • ((familyAlternant p h0).comp q)
  have he : L = K := by
    apply labelledProduct_ext
    intro w
    change familyAlternant p h0 (orderedSpectrumFibreRelabel g p
      (Ideal.Quotient.mk _ (labelledProduct w))) =
        (orderedSign S g : S) * familyAlternant p h0 (Ideal.Quotient.mk _ (labelledProduct w))
    rw [orderedSpectrumFibreRelabel_mk, labelledProduct_rename, familyAlternant_labelledProduct,
      familyAlternant_labelledProduct, planeColumns_perm]
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact LinearMap.congr_fun he f

/-- A permutation of the labels within the two blocks multiplies `inputAlternant` by its sign. -/
theorem inputAlternant_rename (g : Equiv.Perm (Cell μ)) (h : Equiv.Perm (Cell ν)) (f : D) :
    inputAlternant u v hμ hν (Ideal.Quotient.mk (J) (rename (Prod.map (g.sumCongr h) id) f)) =
      (orderedSign S (g.sumCongr h) : S) * inputAlternant u v hμ hν (Ideal.Quotient.mk (J) f) := by
  let L := (inputAlternant u v hμ hν).comp (Ideal.Quotient.mkₐ S (J)).toLinearMap
  let a := g.sumCongr h
  have he : L.comp (rename (Prod.map a id)).toLinearMap = (orderedSign S a : S) • L := by
    apply labelledProduct_ext
    intro w
    change inputAlternant u v hμ hν
      (Ideal.Quotient.mk (J) (rename (Prod.map a id) (labelledProduct w))) =
        (orderedSign S (g.sumCongr h) : S) *
          inputAlternant u v hμ hν (Ideal.Quotient.mk (J) (labelledProduct w))
    rw [labelledProduct_rename, inputAlternant_labelledProduct, inputAlternant_labelledProduct,
      orderedSign_sumCongr, Units.val_mul]
    let l := fun i : Cell μ => w (.inl i)
    let r := fun j : Cell ν => w (.inr j)
    change (planeColumns u (fun i => l (g.symm i))).det *
      (planeColumns v (fun j => r (h.symm j))).det = _
    rw [planeColumns_perm u g l, planeColumns_perm v h r]
    exact mul_mul_mul_comm _ _ _ _
  exact LinearMap.congr_fun he f

variable (d : Cell lam ≃ Cell μ ⊕ Cell ν)

/-- The alternation of the output, with the labels indexed by the cells of the two inputs through
the bijection `d`. -/
def outputAlternant (h0 : (0, 0) ∈ lam.cells) (d : Cell lam ≃ Cell μ ⊕ Cell ν) : Module.Dual S A :=
  (familyAlternant p h0).comp (orderedSpectrumFibreRelabel d.symm p).toLinearMap

/-- A permutation of the labels multiplies `outputAlternant` by its sign. -/
theorem outputAlternant_relabel (g : Equiv.Perm (Y)) (x : A) :
    outputAlternant p h0 d (orderedSpectrumFibreRelabel g p x) =
      (orderedSign S g : S) * outputAlternant p h0 d x := by
  let E := orderedSpectrumFibreRelabel d.symm p
  have ht : E (orderedSpectrumFibreRelabel g p x) =
      orderedSpectrumFibreRelabel (d.symm.permCongr g) p (E x) := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [E, orderedSpectrumFibreRelabel_mk, rename_rename]
    apply congrArg (Ideal.Quotient.mk _)
    have he : (Prod.map d.symm (id : Fin 2 → Fin 2)) ∘ Prod.map g id =
        Prod.map (d.symm.permCongr g) id ∘ Prod.map d.symm id := by
      funext z
      simp [Prod.map]
    rw [he]
  change familyAlternant p h0 (E (orderedSpectrumFibreRelabel g p x)) =
    (orderedSign S g : S) * familyAlternant p h0 (E x)
  rw [ht, familyAlternant_relabel, orderedSign, Equiv.Perm.sign_permCongr]
  rfl

/-- Every linear functional on the ordered output is multiplication by an element followed by
`outputAlternant`. -/
theorem outputAlternant_surjective (l : Module.Dual S A) :
    ∃ x : A, ∀ y, outputAlternant p h0 d (x * y) = l y := by
  let E := orderedSpectrumFibreRelabel d.symm p
  obtain ⟨z, hz⟩ := familyPairing_surjective p h0 (l.comp E.symm.toLinearMap)
  refine ⟨E.symm z, fun y => ?_⟩
  change familyAlternant p h0 (E (E.symm z * y)) = l y
  rw [map_mul E, E.apply_symm_apply]
  change familyPairing p h0 z (E y) = _
  rw [hz, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, E.symm_apply_apply]

end
end UnionCorr.Plucker
