import StanleyConj.DolegaRefinement
import StanleyConj.DolegaRows
import Mathlib.Data.Fintype.Sigma

/-!
# The number of labels in each block

The construction in §3 of `notes/macdonald_cumulants/schur_positivity.md` uses one label for each
cell of each input diagram. This file proves that in every allocation of the labels to the blocks of
a set partition, a block receives as many labels as its rowwise sum has cells.
-/

namespace Dolega.Moving
noncomputable section
open Classical Finset Refinement

variable {ι : Type} (lam : ι → YoungDiagram)

/-- Label each input separately, even for repeated diagrams. -/
abbrev Label := Σ i, Fin (lam i).size

/-- The reference assignment, which sends each label to its input. -/
abbrev input : Label lam → ι := Sigma.fst

/-- An input has as many labels as cells. -/
theorem input_size (i : ι) : Nat.card {l // input lam l = i} = (lam i).size := by
  let e : {l // input lam l = i} ≃ Fin (lam i).size :=
    { toFun := fun ⟨⟨j, l⟩, h⟩ => (show j = i from h) ▸ l
      invFun := fun k => ⟨⟨i,k⟩,rfl⟩
      left_inv := by rintro ⟨⟨j,l⟩, h⟩; change j = i at h; subst j; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fin]

variable [Fintype ι]

/-- The inputs assigned to a block of the set partition. -/
def members (π : Setoid ι) (B : Quotient π) :=
  univ.filter fun i => Quotient.mk π i = B

/-- In every allocation a block has as many labels as its rowwise sum has cells. -/
theorem allocation_size (π : Setoid ι) (a : Allocation (input lam) π) (B : Quotient π) :
    Nat.card {l // a.val l = B} = (Rows.rowSum lam (members π B)).size := by
  obtain ⟨_, g, rfl⟩ := a
  let p (i : ι) := Quotient.mk π i = B
  let e := Equiv.subtypeEquivOfSubtype (p := fun l => p (input lam l)) g
  let f := Equiv.subtypeSigmaEquiv (fun i => Fin (lam i).size) p
  rw [Nat.card_congr (e.trans f), Nat.card_eq_fintype_card, Fintype.card_sigma,
    Rows.size_rowSum]
  simp only [Fintype.card_fin]
  exact (sum_subtype (p := p) (members π B) (by simp [p, members]) (fun i => (lam i).size)).symm

end
end Dolega.Moving
