import StanleyConj.UnionFibreFrobenius

/-!
# Allocations of labels and products of Frobenius characteristics

Let N labels be divided among several blocks. The symmetric group on N letters acts on the sum, over
all such allocations, of the tensor products of representations of the block groups. This file
proves that the Frobenius characteristic of that sum is the product of the characteristics of the
blocks, for any number of blocks. This gives the character of the fibre at the origin in §3,
(3)–(4), of `notes/macdonald_cumulants/schur_positivity.md`.

An allocation is represented by a bijection from the disjoint union of the block labels to the
global labels. Each allocation is counted once for every ordering inside the blocks, so the sum is
divided by the order of the product of the block groups. The power-sum average is that of Haiman,
*Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*, arXiv:math/0010246v2, §3.9,
(53), p. 22, https://arxiv.org/pdf/math/0010246v2#page=22.
-/

namespace Dolega
noncomputable section
open Classical Finset Equiv UnionCorr.Isospectral SymFun

/-- Separate one block from a disjoint union of label sets. -/
def separateBlock {I : Type} (A : Option I → Type) :
    (Σ i, A i) ≃ A none ⊕ (Σ i, A (some i)) where
  toFun
    | ⟨none, x⟩ => .inl x
    | ⟨some i, x⟩ => .inr ⟨i, x⟩
  invFun
    | .inl x => ⟨none, x⟩
    | .inr ⟨i, x⟩ => ⟨some i, x⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl

variable {I : Type} [Fintype I]

/-- The cycle type of a product of block permutations is the sum of their cycle types, fixed points
included. -/
theorem permutationPowerType_sigma (A : I → Type) [∀ i, Fintype (A i)]
    (g : ∀ i, Perm (A i)) :
    permutationPowerType (Perm.sigmaCongrRight g) = ∑ i, permutationPowerType (g i) := by
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ (B : J → Type) [∀ i, Fintype (B i)] (h : ∀ i, Perm (B i)),
      permutationPowerType (Perm.sigmaCongrRight h) = ∑ i, permutationPowerType (h i))
    ?_ ?_ ?_ I A g
  · intro J K _ e ih B _ h
    let _ := Fintype.ofEquiv K e.symm
    let E := sigmaCongrLeft (β := B) e
    let p := Perm.sigmaCongrRight fun j => h (e j)
    have hp : E.permCongr p = Perm.sigmaCongrRight h := by
      apply Equiv.ext
      intro x
      obtain ⟨⟨j,y⟩, rfl⟩ := E.surjective x
      rw [permCongr_apply, symm_apply_apply]
      rfl
    rw [← hp, permutationPowerType_relabel, ← e.sum_comp (fun i => permutationPowerType (h i))]
    exact ih (fun j => B (e j)) (fun j => h (e j))
  · intro B _ h
    rw [sum_of_isEmpty, ← PowType.size_eq_zero_iff, permutationPowerType_size]
    simp
  · intro J _ ih B _ h
    let E := separateBlock B
    have hp : E.permCongr (Perm.sigmaCongrRight h) =
        (h none).sumCongr (Perm.sigmaCongrRight fun j => h (some j)) := by
      apply Equiv.ext
      rintro (_ | ⟨_, _⟩) <;> rfl
    rw [← permutationPowerType_relabel E, hp, permutationPowerType_sumCongr, Fintype.sum_option]
    exact congrArg (permutationPowerType (h none) + ·)
      (ih (fun j => B (some j)) (fun j => h (some j)))

/-- A product of power-sum monomials is the monomial of the sum of the cycle types. -/
theorem prod_pMon (w : I → PowType) :
    ∏ i, (pMon (w i) : SymFun ℂ) = pMon (∑ i, w i) := by
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp [pMon_zero]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ih]
    simp [pMon]

/-- The product of the permutation groups of the blocks. -/
abbrev BlockGroup (s : I → YoungDiagram) := ∀ i, Perm (Fin (s i).size)

/-- The disjoint union of the label sets of the blocks. Blocks with equal shapes have different
labels. -/
abbrev Labels (s : I → YoungDiagram) := Σ i, Fin (s i).size

/-- The trace of a torus element and a block permutation on the tensor product of the fibres of the
blocks. -/
def blockTrace (s : I → YoungDiagram) (z : PlaneTorus) (g : BlockGroup s) : ℂ :=
  ∏ i, orderedMonomialFibreCharacter (s i) z (g i)

/-- The Frobenius characteristic of a fibre, written as an average over the permutation group with
any chosen enumeration. -/
theorem fibreAverage (A : Type) [Fintype A] [e : Fintype (Perm A)]
    (lam : YoungDiagram) (z : PlaneTorus) :
    fibreFrobenius lam z A =
      (Fintype.card (Perm A) : ℂ)⁻¹ • ∑ g : Perm A,
        orderedMonomialFibreCharacter lam z g • pMon (permutationPowerType g) := by
  let d : Fintype (Perm A) := by clear e; infer_instance
  rw [Subsingleton.elim e d]
  rfl

/-- The product of the Frobenius characteristics of the fibres is one average over the product of
the block groups. For two factors this is `UnionCorr.Isospectral.fibreFrobenius_mul`. -/
theorem prod_fibreFrobenius (s : I → YoungDiagram) (z : PlaneTorus) :
    ∏ i, fibreFrobenius (s i) z (Fin (s i).size) =
      (Fintype.card (BlockGroup s) : ℂ)⁻¹ •
        ∑ g : BlockGroup s, blockTrace s z g • pMon (permutationPowerType (Perm.sigmaCongrRight g)) := by
  refine (prod_congr rfl (fun i _ => fibreAverage (Fin (s i).size) (s i) z)).trans ?_
  unfold blockTrace BlockGroup
  rw [prod_smul, prod_inv_distrib, Fintype.card_pi, Nat.cast_prod]
  refine congrArg (fun x : SymFun ℂ =>
    (∏ i, (Fintype.card (Perm (Fin (s i).size)) : ℂ))⁻¹ • x) ?_
  refine (Fintype.prod_sum (fun i (g : Perm (Fin (s i).size)) =>
    orderedMonomialFibreCharacter (s i) z g • (pMon (permutationPowerType g) : SymFun ℂ))).trans ?_
  refine sum_congr rfl fun g _ => ?_
  rw [prod_smul, permutationPowerType_sigma]
  exact congrArg (fun x : SymFun ℂ => blockTrace s z g • x)
    (prod_pMon (fun i => permutationPowerType (g i)))

variable {L : Type} [Fintype L]

/-- The trace on the sum over all allocations of the labels to the blocks. The sum over bijections
counts every allocation once for each ordering inside the blocks, and the factor in front corrects
this. A permutation contributes only through the allocations it preserves. -/
def allocationTrace (s : I → YoungDiagram) (z : PlaneTorus) (g : Perm L) : ℂ :=
  (Fintype.card (BlockGroup s) : ℂ)⁻¹ *
    ∑ e : Labels s ≃ L, ∑ h : BlockGroup s,
      if e.permCongr (Perm.sigmaCongrRight h) = g then blockTrace s z h else 0

/-- The Frobenius characteristic of a class function, Haiman's average (53) over the permutations of
a fixed label set. -/
def frobenius (χ : Perm L → ℂ) : SymFun ℂ :=
  (Fintype.card (Perm L) : ℂ)⁻¹ • ∑ g, χ g • pMon (permutationPowerType g)

/-- The Frobenius characteristic of the trace on allocations is the product of the characteristics
of the blocks. Blocks may be empty. -/
theorem frobenius_allocationTrace (s : I → YoungDiagram) (z : PlaneTorus)
    (hL : Fintype.card L = ∑ i, (s i).size) :
    frobenius (L := L) (allocationTrace s z) =
      ∏ i, fibreFrobenius (s i) z (Fin (s i).size) := by
  have hcard : Fintype.card (Labels s) = Fintype.card L := by
    simp [Labels, Fintype.card_sigma, hL]
  have hc : Fintype.card (Labels s ≃ L) = Fintype.card (Perm L) :=
    Fintype.card_congr (equivCongr (Fintype.equivOfCardEq hcard) (Equiv.refl L))
  have hn : (Fintype.card (Perm L) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [prod_fibreFrobenius]
  unfold frobenius allocationTrace
  simp only [mul_smul, sum_smul]
  rw [← smul_sum, sum_comm]
  have hsum (e : Labels s ≃ L) :
      ∑ g : Perm L, ∑ h : BlockGroup s,
        (if e.permCongr (Perm.sigmaCongrRight h) = g then blockTrace s z h else 0) •
          (pMon (permutationPowerType g) : SymFun ℂ) =
        ∑ h : BlockGroup s, blockTrace s z h • pMon (permutationPowerType (Perm.sigmaCongrRight h)) := by
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    simp only [ite_smul, zero_smul, sum_ite_eq, mem_univ, ite_true, permutationPowerType_relabel]
  simp_rw [hsum]
  rw [sum_const, card_univ, hc, ← Nat.cast_smul_eq_nsmul ℂ, smul_comm, inv_smul_smul₀ hn]

end
end Dolega
