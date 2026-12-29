import StanleyConj.UnionPluckerPairing

/-!
# Labelled products and coordinate columns

These lemmas are used in steps 2 and 3 of the proof in
`notes/grojnowski_union/grassmannian_section.md`. A labelled product takes one polynomial in `x` and
`y` for each label, evaluates it at the point with that label, and multiplies the results. Linear
maps out of the labelled polynomial ring are determined by their values on labelled products
(`labelledProduct_ext`). The alternation of a labelled product is the determinant of the matrix
whose columns are the coordinates of the polynomials (`familyAlternant_labelledProduct`).

A quotient of the output given by a matrix `P` and the chart point that represents it have two bases
of the same module. Their determinants differ by one unit, which is the same for all lists of
columns (`MatchesQuotient.det_comparison`).
-/

open MvPolynomial
open scoped Matrix TensorProduct

namespace UnionCorr.Plucker
open Isospectral

noncomputable section
set_option maxHeartbeats 800000

variable {S ι κ : Type} [CommRing S] [Fintype ι] [Fintype κ]
local notation "Plane" => MvPolynomial (Fin 2) S

/-- The product over the labels `i` of the polynomial `w i` in the variables with label `i`. -/
def labelledProduct (w : ι → Plane) : MvPolynomial (ι × Fin 2) S :=
  ∏ i, rename (Prod.mk i) (w i)

/-- The product of two labelled products is the labelled product of the products at each label. -/
theorem labelledProduct_mul (u v : ι → Plane) :
    labelledProduct (fun i => u i * v i) = labelledProduct u * labelledProduct v := by
  simp only [labelledProduct, map_mul, Finset.prod_mul_distrib]

/-- Permuting the labels of a labelled product permutes its list of polynomials. -/
theorem labelledProduct_rename (e : ι ≃ κ) (w : ι → Plane) :
    rename (Prod.map e (id : Fin 2 → Fin 2)) (labelledProduct w) =
      labelledProduct (fun j => w (e.symm j)) := by
  unfold labelledProduct
  rw [map_prod, ← Equiv.prod_comp e (fun j => rename (Prod.mk j) (w (e.symm j)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [rename_rename, e.symm_apply_apply]
  rfl

/-- Two linear maps out of the labelled polynomial ring are equal if they agree on all labelled
products. In the induction, the polynomial with the same label absorbs a new variable. -/
theorem labelledProduct_ext {M : Type} [AddCommGroup M] [Module S M]
    {L K : MvPolynomial (ι × Fin 2) S →ₗ[S] M}
    (h : ∀ w, L (labelledProduct w) = K (labelledProduct w)) : L = K := by
  classical
  have aux (g : MvPolynomial (ι × Fin 2) S) (w : ι → Plane) :
      L (g * labelledProduct w) = K (g * labelledProduct w) := by
    induction g using MvPolynomial.induction_on generalizing w with
    | C c =>
      rw [← MvPolynomial.smul_eq_C_mul, map_smul, map_smul, h]
    | add f g hf hg => rw [add_mul, map_add, map_add, hf, hg]
    | mul_X g d hg =>
      obtain ⟨i, j⟩ := d
      let u : ι → Plane := fun l => if l = i then X j else 1
      have hu : labelledProduct u = X (i, j) := by
        unfold labelledProduct
        rw [Finset.prod_eq_single i]
        · simp [u]
        · intro l _ hl
          simp [u, hl]
        · simp
      rw [mul_assoc, ← hu, ← labelledProduct_mul, hg]
  exact LinearMap.ext fun g => by simpa [labelledProduct] using aux g (fun _ => 1)

variable {lam μ ν : YoungDiagram} {a b : ℕ} [Algebra ℂ S]
variable (p : ChartRing lam →ₐ[ℂ] S)
local notation "π" => Ideal.Quotient.mk (Subtype.val (chartFamilyEquiv lam p))

/-- The coordinates in the output basis of the class of a polynomial in `x` and `y`. -/
def planeColumn : Plane →ₗ[S] (Cell lam → S) :=
  (monomialBasis p).equivFun.toLinearMap.comp (Ideal.Quotient.mkₐ S (chartFamilyEquiv lam p).1).toLinearMap

/-- Every vector of coordinates comes from a polynomial in `x` and `y`. -/
theorem planeColumn_surjective : Function.Surjective (planeColumn p) := by
  intro v
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective ((monomialBasis p).equivFun.symm v)
  exact ⟨f, (congrArg (monomialBasis p).equivFun hf).trans (LinearEquiv.apply_symm_apply _ _)⟩

/-- Multiplying a polynomial by `g` multiplies its coordinates by the matrix of multiplication by
`g`. -/
theorem planeColumn_mul (g f : Plane) :
    planeColumn p (g * f) = Algebra.leftMulMatrix (monomialBasis p) (π g) *ᵥ planeColumn p f := by
  change (monomialBasis p).equivFun (π (g * f)) = _
  rw [map_mul]
  exact (Algebra.leftMulMatrix_mulVec_repr (monomialBasis p) (π g) (π f)).symm

/-- The coordinates agree with the coefficient map `ChartBasis.phi`, which defines the alternation
on the ordered algebra. -/
theorem planeColumn_eq_phi (h0 : (0, 0) ∈ lam.cells) (f : Plane) :
    planeColumn p f = ChartBasis.phi (chartHomEquiv lam p).2 h0 f := by
  let i : Cell lam := ⟨(0, 0), h0⟩
  have hi : planeColumn p (cellMono i.1) = Pi.single i 1 := by
    change (monomialBasis p).equivFun (π (cellMono i.1)) = _
    rw [← monomialBasis_apply]
    ext j
    simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  have H := planeColumn_mul p f (cellMono i.1)
  rw [hi, leftMulMatrix_mk] at H
  have hc : (cellMono i.1 : Plane) = 1 := by simp [i, cellMono]
  rw [hc, mul_one] at H
  exact H

/-- The matrix whose columns are the coordinates of a list of polynomials. -/
def planeColumns (w : ι → Plane) : Matrix (Cell lam) ι S :=
  Matrix.of (fun i j => planeColumn p (w j) i)

/-- The alternation of a labelled product is the determinant of the matrix of coordinates of its
polynomials. -/
theorem familyAlternant_labelledProduct (h0 : (0, 0) ∈ lam.cells) (w : Cell lam → Plane) :
    familyAlternant p h0 (Ideal.Quotient.mk _ (labelledProduct w)) =
      (planeColumns p w).det := by
  change orderedAlternatingCoefficient (chartHomEquiv lam p).2 h0 (labelledProduct w) = _
  rw [labelledProduct, orderedAlternatingCoefficient_prod, ← Matrix.det_transpose (planeColumns p w)]
  apply congrArg Matrix.det
  ext i j
  exact congrFun (planeColumn_eq_phi p h0 (w i)).symm j

/-- Let the chart point `q` represent the quotient given by `P`. For every list of polynomials, the
determinant of their coordinates in the basis of `q` is a fixed unit times the determinant of `P`
applied to their coordinates in the output basis. The unit does not depend on the list. -/
theorem MatchesQuotient.det_comparison {P : Matrix (Fin a) (Cell lam) S}
    {q : ChartRing μ →ₐ[ℂ] S} (hP : IsSplitQuotient P) (h : MatchesQuotient p P q)
    (s : Fin a ≃ Cell μ) :
    ∃ d : S, IsUnit d ∧ ∀ w : Cell μ → Plane,
      (planeColumns q w).det = d * (P * planeColumns p (w ∘ s)).det := by
  let L := P.mulVecLin.comp (planeColumn p)
  have hL : Function.Surjective L := by
    intro x
    obtain ⟨y, hy⟩ := hP.surjective p x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨f, hy⟩
  have hker : L.ker ≤ (planeColumn q).ker := by
    intro g hg
    have hg' := (h g).mpr hg
    change (monomialBasis q).equivFun (Ideal.Quotient.mk _ g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg', map_zero]
  obtain ⟨B, hB⟩ := LinearMap.exists_comp_eq_of_ker_le hL hker
  let D := (LinearMap.toMatrix' B).submatrix s id
  have hd (w : Cell μ → Plane) :
      (planeColumns q w).det = D.det * (P * planeColumns p (w ∘ s)).det := by
    rw [← Matrix.det_submatrix_equiv_self s (planeColumns q w), ← Matrix.det_mul]
    apply congrArg Matrix.det
    ext i j
    change planeColumn q (w (s j)) (s i) = (LinearMap.toMatrix' B *ᵥ L (w (s j))) (s i)
    rw [LinearMap.toMatrix'_mulVec]
    exact congrFun (LinearMap.congr_fun hB (w (s j))).symm (s i)
  refine ⟨D.det, ?_, hd⟩
  let w : Cell μ → Plane := fun i => cellMono i.1
  have hw : planeColumns q w = 1 := by
    ext i j
    change (monomialBasis q).equivFun (Ideal.Quotient.mk _ (cellMono j.1)) i = _
    rw [← monomialBasis_apply, Module.Basis.equivFun_self, Matrix.one_apply]
    simp only [eq_comm]
  have hd' := hd w
  rw [hw, Matrix.det_one] at hd'
  exact isUnit_of_mul_isUnit_left (hd' ▸ isUnit_one)

end
end UnionCorr.Plucker
