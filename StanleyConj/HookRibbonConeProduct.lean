import StanleyConj.HookRibbonConeWeights
import StanleyConj.UnionTangentCoordsChange
import StanleyConj.WGALowTensor

/-!
# The K-polynomial of a cone isomorphic to a product

Suppose a graded quotient is isomorphic to the coordinate ring of a
cone in its tangent space times an affine space. Comparing degree one
recovers the linear equation weights in the original embedding. Each
such weight contributes one factor to the K-polynomial. The free
variables contribute none.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial

variable {B C H L : Type} {I : Ideal (MvPolynomial B ℂ)} {J : Ideal (MvPolynomial C ℂ)}
  {w : B → L →₀ ℤ} {v : C → L →₀ ℤ} {f : H → L →₀ ℤ}
  {δ : (L →₀ ℤ) →+ ℤ}

/-- Extending an ideal whose elements vanish to order at least two
by free variables introduces no linear terms, including in the new variables. -/
theorem linear_coeff_map_inl (hzero : ∀ q ∈ J, coeff 0 q = 0)
    (hlin : ∀ q ∈ J, ∀ i, coeff (Finsupp.single i 1) q = 0) :
    ∀ q ∈ J.map (rename (Sum.inl : C → C ⊕ H)), ∀ i, coeff (Finsupp.single i 1) q = 0 := by
  classical
  have sub : J ≤ degGe 2 := by
    intro q hq
    rw [mem_degGe_iff_coeff]
    intro d hd
    by_cases hz : d.degree = 0
    · obtain rfl := (Finsupp.degree_eq_zero_iff _).mp hz
      exact hzero _ hq
    · obtain ⟨i, rfl⟩ := LinCone.exists_eq_single_of_degree_eq_one (show d.degree = 1 by omega)
      exact hlin _ hq i
  have mp : J.map (rename (Sum.inl : C → C ⊕ H)) ≤ degGe 2 :=
    Ideal.map_le_iff_le_comap.mpr fun _ hq => WGA.Low.rename_mem_degGe _ (sub hq)
  intro q hq i
  exact (mem_degGe_iff_coeff _ _).mp (mp hq) _ (by simp)

variable [Fintype B] [Fintype C] [Fintype H] [DecidableEq L]

/-- The ambient weights remaining after subtracting the tangent weights
of the model and of the free factor, with their multiplicities. -/
def equationWeights (w : B → L →₀ ℤ) (v : C → L →₀ ℤ) (f : H → L →₀ ℤ) :
    Multiset (L →₀ ℤ) :=
  Finset.univ.val.map w - Finset.univ.val.map (Sum.elim v f)

/-- A graded quotient isomorphism determines the K-polynomial and the number
of linear equations in the ambient space. The three coordinate systems have
degree one under the same functional, and the model has no constant or
linear terms in its ideal. -/
theorem GradedQuotientEquiv.product [DecidableEq B] [DecidableEq C] [DecidableEq H]
    {e : (MvPolynomial B ℂ ⧸ I) ≃ₐ[ℂ]
      (MvPolynomial (C ⊕ H) ℂ ⧸ J.map (rename Sum.inl))}
    (he : GradedQuotientEquiv w (Sum.elim v f) e) (hJ : IsHomogeneousIdeal v J)
    (hw : ∀ i, δ (w i) = 1) (hv : ∀ i, δ (v i) = 1) (hf : ∀ i, δ (f i) = 1)
    (hzero : ∀ q ∈ J, coeff 0 q = 0) (hlin : ∀ q ∈ J, ∀ i, coeff (Finsupp.single i 1) q = 0) :
    kPoly w I = altSumM (equationWeights w v f) (kPoly v J) ∧
    (equationWeights w v f).card + (Fintype.card C + Fintype.card H) = Fintype.card B := by
  have hJ' := isHomogeneousIdeal_map_rename_inl v f J hJ
  have hd : ∀ i, δ (Sum.elim v f i) = 1 := Sum.rec hv hf
  have hp : IsPositiveGrading (Sum.elim v f) := ⟨δ, fun i => by rw [hd]; decide⟩
  have hle := he.weights_le hJ' hw hd (linear_coeff_map_inl hzero hlin)
  constructor
  · rw [he.kPoly_eq hJ' hle, kPoly_map_rename_inl v f hp J hJ]
    rfl
  · have eq := congrArg Multiset.card (tsub_add_cancel_of_le hle)
    change (equationWeights w v f + Finset.univ.val.map (Sum.elim v f)).card =
      (Finset.univ.val.map w).card at eq
    simpa using eq

/-- The ambient tangent coordinates for a triple of the correct size
have cardinality four times the size of the output diagram. -/
theorem ambient_card {μ ν lam : YoungDiagram} (A : TangentCoordinates μ ν lam)
    (hs : lam.size = μ.size + ν.size) : Fintype.card A.Coord = 4 * lam.size := by
  have h (ρ : YoungDiagram) : (tangentWts ρ).card = 2 * ρ.size := by
    simp [tangentWts, YoungDiagram.size, two_mul]
  have eq := congrArg Multiset.card A.weights_eq_vtWts
  simp [vtWts, h] at eq
  omega

/-- A pair of square matrices of size `p` and two scalar pivots
have `2(p²+1)` coordinates altogether. -/
theorem matrix_coord_card (p : ℕ) : Fintype.card (YCoord p) = 2 * (p^2 + 1) := by
  let e : YCoord p ≃ ((Fin p × Fin p) ⊕ (Fin p × Fin p)) ⊕ Bool :=
    { toFun := fun
        | .A i j => .inl (.inl (i,j))
        | .B j i => .inl (.inr (j,i))
        | .U => .inr false
        | .V => .inr true
      invFun := fun
        | .inl (.inl (i,j)) => .A i j
        | .inl (.inr (j,i)) => .B j i
        | .inr false => .U
        | .inr true => .V
      left_inv := by intro m; cases m <;> rfl
      right_inv := by rintro ((⟨_,_⟩ | ⟨_,_⟩) | (_ | _)) <;> rfl }
  rw [Fintype.card_congr e]
  simp [two_mul, sq]
  omega

end SymFun.HookRibbon.Characters
