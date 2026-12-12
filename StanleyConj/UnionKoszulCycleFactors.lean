import StanleyConj.UnionFibreFrobenius
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Cycle factors of the Koszul determinant

For each cycle of length `k`, the two plane directions contribute
`(1 - x^k) (1 - y^k)` to the alternating trace on the Koszul arguments.
The one-coordinate factor is the power-sum substitution of Haiman,
*Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*,
§3.9, (59)–(61).
-/

namespace UnionCorr.Isospectral
noncomputable section
open Equiv.Perm
set_option backward.isDefEq.respectTransparency false

variable {R ι κ : Type*} [CommRing R]

/-- The matrix of `1 - xg` in the basis permuted by `g`.
Column `j` is the difference of the basis vector at `j` and `x` times
the basis vector at `g j`. -/
private def cycleMatrix [DecidableEq ι] (x : R) (g : Equiv.Perm ι) : Matrix ι ι R :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i = g j then x else 0)

/-- One cyclic permutation of positive length `n+1` contributes `1 - x^(n+1)`.
Splitting the last column into its two entries gives two triangular determinants,
the second after rotating its columns. This also allows a cycle of length one. -/
private theorem cycleMatrix_det_rotate (x : R) (n : ℕ) :
    (cycleMatrix x (finRotate (n+1))).det = 1 - x^(n+1) := by
  let g := finRotate (n+1)
  let l := Fin.last n
  let M := cycleMatrix x g
  let u (i : Fin (n+1)) : R := if i = l then 1 else 0
  let v (i : Fin (n+1)) : R := -(if i = g l then x else 0)
  let A := M.updateCol l u
  let B := M.updateCol l v
  have hsplit : M.det = A.det + B.det := by
    change M.det = (M.updateCol l u).det + (M.updateCol l v).det
    rw [← Matrix.det_updateCol_add]
    have huv : u + v = fun i => M i l := by ext i; simp [u, v, M, cycleMatrix, sub_eq_add_neg]
    rw [huv, Matrix.updateCol_eq_self]
  have hlt {j : Fin (n+1)} (hj : j ≠ l) : j < g j := (lt_finRotate_iff_ne_last j).mpr hj
  have hA (i j : Fin (n+1)) (h : i ≤ j) : A i j = if i = j then 1 else 0 := by
    by_cases hj : j = l
    · subst j; simp [A, u]
    · simp [A, hj, M, cycleMatrix, (lt_of_le_of_lt h (hlt hj)).ne]
  let B' := B.submatrix id g.symm
  have hB (i j : Fin (n+1)) (h : j ≤ i) :
      B' i j = -(if i = j then x else 0) := by
    change B i (g.symm j) = _
    by_cases hj : g.symm j = l
    · have he : g l = j := by rw [← hj, Equiv.apply_symm_apply]
      rw [hj]; simp [B, v, he]
    · have hlt' := hlt hj
      rw [Equiv.apply_symm_apply] at hlt'
      simp [B, hj, M, cycleMatrix, (lt_of_lt_of_le hlt' h).ne']
  have hAd : A.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [hA _ _ le_rfl]
    · intro i j h
      change i < j at h
      rw [hA i j h.le, if_neg h.ne]
  have hBd : B'.det = (-x)^(n+1) := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hB _ _ le_rfl]
    · intro i j h
      change j < i at h
      rw [hB i j h.le, if_neg h.ne', neg_zero]
  have he : B = B'.submatrix id g := by ext i j; simp [B']
  have hsign : (↑(↑(sign g) : ℤ) : R) = (-1 : R)^n := by
    simp [g, sign_finRotate]
  rw [hsplit, hAd, he, Matrix.det_permute', hBd, hsign, neg_eq_neg_one_mul x, mul_pow,
    pow_succ (-1 : R), ← mul_assoc, ← mul_assoc, ← mul_pow]
  simp [sub_eq_add_neg]

/-- Reindexing a weighted permutation matrix preserves its determinant. -/
private theorem cycleMatrix_det_relabel [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (x : R) (e : ι ≃ κ) (g : Equiv.Perm ι) :
    (cycleMatrix x (e.permCongr g)).det = (cycleMatrix x g).det := by
  have he : (cycleMatrix x (e.permCongr g)).submatrix e e = cycleMatrix x g := by
    ext i j
    simp [cycleMatrix, Equiv.permCongr_apply]
  rw [← he, Matrix.det_submatrix_equiv_self]

/-- Taking a disjoint union of two permutations multiplies their one-coordinate
Koszul determinants, since the two label spaces are diagonal blocks. -/
private theorem cycleMatrix_det_sumCongr [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (x : R) (g : Equiv.Perm ι) (h : Equiv.Perm κ) :
    (cycleMatrix x (g.sumCongr h)).det = (cycleMatrix x g).det * (cycleMatrix x h).det := by
  have he : cycleMatrix x (g.sumCongr h) =
      Matrix.fromBlocks (cycleMatrix x g) 0 0 (cycleMatrix x h) := by
    ext (i|i) (j|j) <;> simp [cycleMatrix]
  rw [he, Matrix.det_fromBlocks_zero₂₁]

/-- The full cycle type of a rotation through `k` labels has one part `k`,
including the identity permutation on a singleton. -/
private theorem permutationPowerType_finRotate (k : ℕ+) :
    permutationPowerType (finRotate (k : ℕ)) = Finsupp.single k 1 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero k)
  have hp : (finRotate (k : ℕ)).partition.parts = {(k : ℕ)} := by
    rw [hn, parts_partition, ← sum_cycleType]
    cases n with
    | zero => simp [show finRotate 1 = 1 from Subsingleton.elim _ _]
    | succ n => simp
  unfold permutationPowerType
  rw [Subsingleton.elim (fun a b : Fin (k : ℕ) => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Fin (k : ℕ))),
    hp, Multiset.map_singleton, PNat.coe_toPNat', Multiset.toFinsupp_singleton]

/-- Every power-sum cycle monomial has a permutation representative built from
rotations. Its one-coordinate determinant is the product over its individual cycles. -/
private theorem exists_cycleMatrix_representative (s : Multiset ℕ+) :
    ∃ (n : ℕ) (g : Equiv.Perm (Fin n)), permutationPowerType g = s.toFinsupp ∧
      ∀ x : R, (cycleMatrix x g).det = (s.map (fun k : ℕ+ => 1 - x^(k : ℕ))).prod := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨0, 1, ?_, fun x => by simp [Matrix.det_isEmpty]⟩
    simp only [map_zero, ← PowType.size_eq_zero_iff, permutationPowerType_size, Fintype.card_fin]
  | cons k s ih =>
    obtain ⟨n, h, he, hd⟩ := ih
    let g := finRotate (k : ℕ)
    refine ⟨k + n, finSumFinEquiv.permCongr (g.sumCongr h), ?_, ?_⟩
    · rw [permutationPowerType_relabel, permutationPowerType_sumCongr, he, permutationPowerType_finRotate,
        ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
    · intro x
      rw [cycleMatrix_det_relabel, cycleMatrix_det_sumCongr, hd, Multiset.map_cons, Multiset.prod_cons]
      have hrot (m : ℕ) (hm : 0 < m) : (cycleMatrix x (finRotate m)).det = 1 - x^m := by
        cases m with
        | zero => omega
        | succ j => exact cycleMatrix_det_rotate x j
      rw [hrot (k : ℕ) k.pos]

/-- Every power-sum monomial of weight `n` indexes the Frobenius class of a
permutation on `n` labels. Take a disjoint cyclic block for each part. -/
theorem exists_permutationPowerType (ρ : PowType) :
    ∃ g : Equiv.Perm (Fin ρ.size), permutationPowerType g = ρ := by
  classical
  obtain ⟨n, g, he, _⟩ := exists_cycleMatrix_representative (R := ℂ) ρ.toMultiset
  rw [Finsupp.toMultiset_toFinsupp] at he
  have hn : Fintype.card (Fin n) = ρ.size := (permutationPowerType_size g).symm.trans (congrArg PowType.size he)
  exact ⟨(Fintype.equivFinOfCardEq hn).permCongr g, (permutationPowerType_relabel _ _).trans he⟩

/-- For any permutation on a finite label set, `det(1 - xg)` has one factor
`1 - x^k` for each cycle of length `k`. This is the Koszul factor in a
single plane direction, over any commutative ring. -/
private theorem cycleMatrix_det [Fintype ι] [DecidableEq ι] (x : R) (g : Equiv.Perm ι) :
    (cycleMatrix x g).det =
      ((permutationPowerType g).toMultiset.map (fun k : ℕ+ => 1 - x^(k : ℕ))).prod := by
  classical
  obtain ⟨n, h, he, hd⟩ := exists_cycleMatrix_representative (R := R) (permutationPowerType g).toMultiset
  rw [Finsupp.toMultiset_toFinsupp] at he
  have hn : Fintype.card ι = n := by
    simpa only [permutationPowerType_size, Fintype.card_fin] using congrArg PowType.size he.symm
  let e := Fintype.equivFinOfCardEq hn
  have hc := permutationPowerType_eq_iff_isConj.mp ((permutationPowerType_relabel e g).trans he.symm)
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  calc
    _ = (cycleMatrix x (e.permCongr g)).det := (cycleMatrix_det_relabel x e g).symm
    _ = (cycleMatrix x h).det := by
      rw [← hu, ← Equiv.permCongr_eq_mul]
      exact (cycleMatrix_det_relabel x u (e.permCongr g)).symm
    _ = _ := hd x


/-- Evaluating `pₖ` at `1 - x^k` on the cycle monomial gives the one-coordinate
Koszul determinant. In this multiset formula fixed labels contribute `1 - x`. -/
def koszulCycleFactor (x : ℂ) (ρ : PowType) : ℂ :=
  (ρ.toMultiset.map (fun k : ℕ+ => 1 - x^(k : ℕ))).prod

/-- The free module of labelled plane directions splits into its two coordinate
blocks. Each length-`k` cycle of the permutation contributes a factor
`(1 - x^k) (1 - y^k)` to the alternating exterior trace, at every torus parameter. -/
theorem orderedKoszulDet_eq_cycleFactors [Fintype ι] (t : PlaneTorus) (g : Equiv.Perm ι) :
    LinearMap.det (1 - orderedKoszulDirections t g) =
      koszulCycleFactor (t 0) (permutationPowerType g) *
        koszulCycleFactor (t 1) (permutationPowerType g) := by
  classical
  let b : Module.Basis (ι × Fin 2) ℂ _ := Finsupp.basisSingleOne (R := ℂ)
  have hm : LinearMap.toMatrix b b (1 - orderedKoszulDirections t g) =
      Matrix.blockDiagonal (fun d : Fin 2 => cycleMatrix (t d : ℂ) g) := by
    ext ⟨i,d⟩ ⟨j,f⟩
    by_cases hd : d = f
    · subst f
      simp [LinearMap.toMatrix_apply, b, orderedKoszulDirections, planeDirectionRepresentation,
        Matrix.blockDiagonal_apply, cycleMatrix, Finsupp.single_apply, eq_comm]
    · simp [LinearMap.toMatrix_apply, b, orderedKoszulDirections, planeDirectionRepresentation,
        Matrix.blockDiagonal_apply, hd]
  rw [← LinearMap.det_toMatrix b, hm, Matrix.det_blockDiagonal, Fin.prod_univ_two,
    cycleMatrix_det, cycleMatrix_det]
  rfl

/-- Substituting the alphabet `(1-x)X` multiplies the power sum `pₖ` by
`1-x^k`. This is the plethystic substitution in Haiman (2001), §3.9, (59). -/
def koszulPlethysm (x : ℂ) : SymFun ℂ →ₐ[ℂ] SymFun ℂ :=
  MvPolynomial.aeval fun k : ℕ+ => MvPolynomial.C (1 - x^(k : ℕ)) * MvPolynomial.X k

/-- Grouping the cycles of the same length expresses the Koszul factor
as the product of the one-cycle factors raised to their multiplicities. -/
theorem koszulCycleFactor_eq_prod (x : ℂ) (ρ : PowType) :
    koszulCycleFactor x ρ = ρ.prod fun k n => (1 - x^(k : ℕ))^n := by
  induction ρ using Finsupp.induction with
  | zero => simp [koszulCycleFactor, Finsupp.toMultiset_zero]
  | single_add k n ρ _ hn ih =>
    simp only [koszulCycleFactor, Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add,
      Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.map_singleton, Multiset.prod_nsmul,
      Multiset.prod_singleton, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]
    rw [← ih]
    simp [Finsupp.prod, Finsupp.support_single _ hn, koszulCycleFactor]

/-- On a cycle monomial, substituting `(1-x)X` multiplies by the same
factor as the one-coordinate Koszul determinant. -/
theorem koszulPlethysm_pMon (x : ℂ) (ρ : PowType) :
    koszulPlethysm x (SymFun.pMon ρ) = koszulCycleFactor x ρ • SymFun.pMon ρ := by
  open MvPolynomial in
    rw [koszulPlethysm, SymFun.pMon, aeval_monomial, map_one, one_mul, smul_monomial,
      smul_eq_mul, mul_one, monomial_eq, koszulCycleFactor_eq_prod, map_finsuppProd]
    simp only [mul_pow, ← C_pow, Finsupp.prod_mul]

/-- The coefficient at a power-sum exponent is scaled by its cycle factor
under the Koszul plethysm, for every symmetric function. -/
theorem coeff_koszulPlethysm (x : ℂ) (ρ : PowType) (f : SymFun ℂ) :
    MvPolynomial.coeff ρ (koszulPlethysm x f) = koszulCycleFactor x ρ * MvPolynomial.coeff ρ f := by
  open MvPolynomial in
    induction f using MvPolynomial.induction_on' with
    | monomial σ a =>
      have he : monomial σ a = a • (SymFun.pMon σ : SymFun ℂ) := by simp [SymFun.pMon, smul_monomial]
      rw [he, map_smul, koszulPlethysm_pMon]
      simp only [coeff_smul, smul_eq_mul, SymFun.pMon, coeff_monomial]
      split_ifs with hs
      · subst σ; ring
      · ring
    | add f g hf hg => rw [map_add, coeff_add, coeff_add, hf, hg, mul_add]

open Classical in
/-- Applying the two plane-coordinate substitutions to the actual monomial
fibre series inserts its entire Koszul determinant into the Frobenius average.
This is the exterior Euler character. It holds before any assertion about
the vanishing of higher Koszul homology. -/
theorem koszulPlethysm_fibreFrobenius (lam : YoungDiagram) (t : PlaneTorus) (ι : Type*)
    [Fintype ι] :
    koszulPlethysm (t 0) (koszulPlethysm (t 1) (fibreFrobenius lam t ι)) =
      (Fintype.card (Equiv.Perm ι) : ℂ)⁻¹ • ∑ g : Equiv.Perm ι,
        (LinearMap.det (1 - orderedKoszulDirections t g) * orderedMonomialFibreCharacter lam t g) •
          SymFun.pMon (permutationPowerType g) := by
  classical
  simp only [fibreFrobenius, map_smul, map_sum, koszulPlethysm_pMon, orderedKoszulDet_eq_cycleFactors,
    smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  ring

/-- On the one-box output, the functional on `p₁` is the product of the two
one-direction Koszul factors. The singleton fibre contributes its invariant
character, which equals one at every torus parameter. -/
theorem outputFibreFunctional_oneBox_powerSum {lam : YoungDiagram} (hl : lam.size = 1)
    (t : PlaneTorus) :
    outputFibreFunctional lam t (MvPolynomial.X 1) = (1 - (t 0 : ℂ)) * (1 - (t 1 : ℂ)) := by
  classical
  let g : Equiv.Perm (Fin 1) := 1
  have hs : permutationPowerType g = Finsupp.single 1 1 := by
    rw [Subsingleton.elim g (finRotate 1)]
    exact permutationPowerType_finRotate 1
  have hi : g⁻¹ = g := Subsingleton.elim _ _
  have hc : orderedMonomialFibreCharacter lam t g = 1 := by
    have hn : Fintype.card (Fin 1) = lam.size := by simp [hl]
    simpa only [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, inv_one, one_mul,
      Subsingleton.elim (default : Equiv.Perm (Fin 1)) g] using orderedMonomialFibreCharacter_average lam t hn
  change outputFibreFunctional lam t (SymFun.pMon (Finsupp.single 1 1)) = _
  rw [← hs, outputFibreFunctional_pMon, outputPermutationWeight, hi, hc, mul_one,
    orderedKoszulDet_eq_cycleFactors, hs]
  simp [koszulCycleFactor]

end
end UnionCorr.Isospectral
