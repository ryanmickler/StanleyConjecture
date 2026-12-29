import StanleyConj.UnionPluckerColumns

/-!
# Functions in Γ are functionals on the ordered output

This is the last part of step 2 of the proof in `notes/grojnowski_union/grassmannian_section.md`. By
formula (2) of the note, the function `multiplicationDet p e f` is the functional on the ordered
output that multiplies by `f` at each label of the first block and applies the alternation
(`generatorFunctional_apply`). So every function in `Γ` gives a linear functional on the ordered
output (`gammaSpan_factors`). When input chart points represent the quotients given by `P` and `Q`,
the functional `inputAlternant` is a unit times `segrePlucker P Q` on labelled products. If
`segrePlucker P Q` lies in `Γ`, it follows that `inputAlternant` is defined on the ordered output
(`factorsThroughOutput_of_mem_gammaSpan`).
-/

open MvPolynomial
open scoped Matrix TensorProduct

namespace UnionCorr.Plucker
open Isospectral
noncomputable section
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false

variable {S : Type} [CommRing S] [Algebra ℂ S] {lam μ ν : YoungDiagram} {a b : ℕ}
  (p : ChartRing lam →ₐ[ℂ] S) (u : ChartRing μ →ₐ[ℂ] S) (v : ChartRing ν →ₐ[ℂ] S)

local notation "Y" => Cell μ ⊕ Cell ν
local notation "Plane" => MvPolynomial (Fin 2) S
local notation "I" => orderedSpectrumFibreIdeal lam (Y) p
local notation "J" => orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) u v
local notation "D" => MvPolynomial ((Y) × Fin 2) S

/-- The quotient by the ordered product ideal sends a labelled product to the tensor product of its
two parts, one for each block. -/
theorem productQuotient_labelledProduct (w : (Y) → Plane) :
    orderedSpectrumFibreProductQuotientEquiv u v (Ideal.Quotient.mk (J) (labelledProduct w)) =
      Ideal.Quotient.mk (orderedSpectrumFibreIdeal μ (Cell μ) u)
          (labelledProduct (fun i => w (.inl i))) ⊗ₜ[S]
        Ideal.Quotient.mk (orderedSpectrumFibreIdeal ν (Cell ν) v)
          (labelledProduct (fun i => w (.inr i))) := by
  let A := MvPolynomial (Cell μ × Fin 2) S ⧸ orderedSpectrumFibreIdeal μ (Cell μ) u
  let B := MvPolynomial (Cell ν × Fin 2) S ⧸ orderedSpectrumFibreIdeal ν (Cell ν) v
  let E := orderedSpectrumFibreProductQuotientEquiv (ι := Cell μ) (κ := Cell ν) u v
  let z := E.toAlgHom.comp (Ideal.Quotient.mkₐ S (J))
  let x : MvPolynomial (Cell μ × Fin 2) S →ₐ[S] A ⊗[S] B :=
    Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ S _)
  let y : MvPolynomial (Cell ν × Fin 2) S →ₐ[S] A ⊗[S] B :=
    Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ S _)
  have hx (i : Cell μ) : z.comp (rename (Prod.mk (Sum.inl i))) =
      x.comp (rename (Prod.mk i)) := by
    apply MvPolynomial.algHom_ext
    intro d
    change z (rename (Prod.mk (Sum.inl i)) (X d)) = x (rename (Prod.mk i) (X d))
    rw [rename_X, rename_X]
    exact orderedSpectrumFibreProductQuotientEquiv_inl (κ := Cell ν) u v i d
  have hy (i : Cell ν) : z.comp (rename (Prod.mk (Sum.inr i))) =
      y.comp (rename (Prod.mk i)) := by
    apply MvPolynomial.algHom_ext
    intro d
    change z (rename (Prod.mk (Sum.inr i)) (X d)) = y (rename (Prod.mk i) (X d))
    rw [rename_X, rename_X]
    exact orderedSpectrumFibreProductQuotientEquiv_inr (ι := Cell μ) u v i d
  have hz : z (labelledProduct w) = x (labelledProduct (fun i => w (.inl i))) *
      y (labelledProduct (fun i => w (.inr i))) := by
    simp only [labelledProduct, map_prod, map_mul, Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => AlgHom.congr_fun (hx i) (w (.inl i)))
      (Finset.prod_congr rfl fun i _ => AlgHom.congr_fun (hy i) (w (.inr i)))
  refine hz.trans ?_
  dsimp only [x, y, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rfl

/-- On a labelled product, `inputAlternant` is the product of the two determinants of coordinates in
the bases of the two inputs. -/
theorem inputAlternant_labelledProduct (hμ : (0, 0) ∈ μ.cells) (hν : (0, 0) ∈ ν.cells)
    (w : (Y) → Plane) :
    inputAlternant u v hμ hν (Ideal.Quotient.mk (J) (labelledProduct w)) =
      (planeColumns u (fun i => w (.inl i))).det * (planeColumns v (fun i => w (.inr i))).det := by
  rw [inputAlternant, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    productQuotient_labelledProduct, ← familyAlternant_labelledProduct u hμ,
    ← familyAlternant_labelledProduct v hν]
  rfl

variable (s : Fin a ≃ Cell μ) (t : Fin b ≃ Cell ν)

/-- The two blocks of coordinate columns, in the output basis, of a list of polynomials indexed by
the cells of the two inputs. -/
def labelledBlocks (w : (Y) → Plane) : ColumnBlocks lam a b S :=
  (planeColumns p (fun i => w (.inl (s i))), planeColumns p (fun j => w (.inr (t j))))

/-- If `u` and `v` represent the quotients given by `P` and `Q`, then `inputAlternant` is a fixed
unit times `segrePlucker P Q` on every labelled product. -/
theorem inputAlternant_eq_unit_mul_segrePlucker
    (hμ : (0, 0) ∈ μ.cells) (hν : (0, 0) ∈ ν.cells)
    {P : Matrix (Fin a) (Cell lam) S} {Q : Matrix (Fin b) (Cell lam) S}
    (hP : IsSplitQuotient P) (hQ : IsSplitQuotient Q)
    (hu : MatchesQuotient p P u) (hv : MatchesQuotient p Q v) :
    ∃ d : S, IsUnit d ∧ ∀ w : (Y) → Plane,
      inputAlternant u v hμ hν (Ideal.Quotient.mk (J) (labelledProduct w)) =
        d * segrePlucker P Q (labelledBlocks p s t w) := by
  obtain ⟨c, hc, he⟩ := MatchesQuotient.det_comparison p hP hu s
  obtain ⟨d, hd, hf⟩ := MatchesQuotient.det_comparison p hQ hv t
  refine ⟨c * d, hc.mul hd, fun w => ?_⟩
  rw [inputAlternant_labelledProduct, he, hf]
  exact mul_mul_mul_comm _ _ _ _

variable (e : Cell lam ≃ Fin a ⊕ Fin b)

/-- On the coordinate columns of a list of polynomials, `multiplicationDet` is the determinant of
the coordinates of the same list with the polynomials of the first block multiplied by `g`. The
bijection `e` and the numberings of the two inputs give the order of the columns. -/
theorem multiplicationDet_labelledBlocks (g : Plane) (w : (Y) → Plane) :
    let d := e.trans (s.sumCongr t)
    let z : (Y) → Plane := Sum.elim (fun _ => g) (fun _ => 1)
    multiplicationDet p e (Ideal.Quotient.mk (chartFamilyEquiv lam p).1 g)
        (labelledBlocks p s t w) =
      (planeColumns p (fun i => z (d i) * w (d i))).det := by
  dsimp only [multiplicationDet]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.submatrix_apply, planeColumns, Matrix.of_apply, Equiv.trans_apply]
  cases h : e j with
  | inl k =>
    change (Algebra.leftMulMatrix (monomialBasis p)
      (Ideal.Quotient.mk (chartFamilyEquiv lam p).1 g) *ᵥ
      planeColumn p (w (.inl (s k)))) i = planeColumn p (g * w (.inl (s k))) i
    rw [planeColumn_mul]
  | inr k =>
    change planeColumn p (w (.inr (t k))) i = planeColumn p (1 * w (.inr (t k))) i
    rw [one_mul]

/-- The functional on the ordered output that multiplies by `g` at each label of the first block,
renames the labels by the output cells, and applies the alternation. -/
def generatorFunctional (h0 : (0, 0) ∈ lam.cells) (g : Plane) :
    Module.Dual S (D ⧸ I) :=
  let d := e.trans (s.sumCongr t)
  let z : (Y) → Plane := Sum.elim (fun _ => g) (fun _ => 1)
  let E := orderedSpectrumFibreRelabel d.symm p
  ((familyAlternant p h0).comp E.toLinearMap).comp
    (LinearMap.mulLeft S (Ideal.Quotient.mk (I) (labelledProduct z)))

/-- Formula (2) of the note: on a labelled product, the functional `generatorFunctional` has the
value of `multiplicationDet` at the coordinate columns. -/
theorem generatorFunctional_apply (h0 : (0, 0) ∈ lam.cells) (g : Plane) (w : (Y) → Plane) :
    generatorFunctional p s t e h0 g (Ideal.Quotient.mk (I) (labelledProduct w)) =
      multiplicationDet p e (Ideal.Quotient.mk (chartFamilyEquiv lam p).1 g)
        (labelledBlocks p s t w) := by
  let d := e.trans (s.sumCongr t)
  let z : (Y) → Plane := Sum.elim (fun _ => g) (fun _ => 1)
  change familyAlternant p h0 (orderedSpectrumFibreRelabel d.symm p
    (Ideal.Quotient.mk (I) (labelledProduct z) * Ideal.Quotient.mk (I) (labelledProduct w))) = _
  rw [← map_mul, ← labelledProduct_mul, orderedSpectrumFibreRelabel_mk, labelledProduct_rename,
    familyAlternant_labelledProduct, multiplicationDet_labelledBlocks]
  rfl

/-- Every function `F` in `Γ` gives a linear functional on the ordered output whose value on a
labelled product is the value of `F` at its coordinate columns. This does not use the perfect
pairing or the rank of `Γ`. -/
theorem gammaSpan_factors (h0 : (0, 0) ∈ lam.cells)
    {F : ColumnBlocks lam a b S → S} (h : F ∈ gammaSpan p e) :
    ∃ l : Module.Dual S (D ⧸ I), ∀ w : (Y) → Plane,
      l (Ideal.Quotient.mk (I) (labelledProduct w)) = F (labelledBlocks p s t w) := by
  induction h using Submodule.span_induction with
  | mem F h =>
    obtain ⟨f, rfl⟩ := h
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective f
    exact ⟨generatorFunctional p s t e h0 g, generatorFunctional_apply p s t e h0 g⟩
  | zero => exact ⟨0, fun _ => rfl⟩
  | add F G _ _ hF hG =>
    obtain ⟨l, hl⟩ := hF
    obtain ⟨k, hk⟩ := hG
    exact ⟨l + k, fun w => by rw [LinearMap.add_apply, hl, hk, Pi.add_apply]⟩
  | smul c F _ hF =>
    obtain ⟨l, hl⟩ := hF
    exact ⟨c • l, fun w => by rw [LinearMap.smul_apply, hl, Pi.smul_apply]⟩

include s t in
/-- Let `u` and `v` represent the quotients given by `P` and `Q`. If `segrePlucker P Q` lies in `Γ`,
then `inputAlternant` is defined on the ordered output. -/
theorem factorsThroughOutput_of_mem_gammaSpan
    (hμ : (0, 0) ∈ μ.cells) (hν : (0, 0) ∈ ν.cells)
    {P : Matrix (Fin a) (Cell lam) S} {Q : Matrix (Fin b) (Cell lam) S}
    (hP : IsSplitQuotient P) (hQ : IsSplitQuotient Q)
    (hu : MatchesQuotient p P u) (hv : MatchesQuotient p Q v)
    (h : segrePlucker P Q ∈ gammaSpan p e) :
    FactorsThroughOutput p u v hμ hν := by
  let i := e.symm (.inl (s.symm ⟨_, hμ⟩))
  have h0 := lam.up_left_mem (Nat.zero_le _) (Nat.zero_le _) i.2
  obtain ⟨d, _, hd⟩ := inputAlternant_eq_unit_mul_segrePlucker p u v s t hμ hν hP hQ hu hv
  obtain ⟨l, hl⟩ := gammaSpan_factors p s t e h0 h
  let L := (d • l).comp (Ideal.Quotient.mkₐ S (I)).toLinearMap
  let K := (inputAlternant u v hμ hν).comp (Ideal.Quotient.mkₐ S (J)).toLinearMap
  have heq : L = K := by
    apply labelledProduct_ext
    intro w
    change d * l (Ideal.Quotient.mk (I) (labelledProduct w)) =
      inputAlternant u v hμ hν (Ideal.Quotient.mk (J) (labelledProduct w))
    rw [hl, hd]
  exact ⟨d • l, fun f => LinearMap.congr_fun heq f⟩

end
end UnionCorr.Plucker
