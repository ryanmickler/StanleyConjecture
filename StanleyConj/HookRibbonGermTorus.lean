import StanleyConj.HookRibbonGermSplit
import StanleyConj.HookRibbonConeIntrinsic

/-!
# Independent matrix and normal characters on the hook tangent cone

We refine the grading by plane characters and ordinary degree with the
matrix characters of `Y_{a,b}` and one torus variable for every linear
equation. Restriction forgets the extra characters. The matrix torus
acts on the scheme because both gradings are homogeneous on the
matrix ideal, and the linear equations form a separate coordinate block.
The grading is fixed before choosing any chamber or evaluating a character.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial

variable {p a b : ℕ} {E : Type}

/-- Basis of the enlarged character lattice. The first summand records
the plane action and ordinary degree, the second the matrix action and
the last the independent rescalings of the equations indexed by `E`. -/
abbrev GermBasis (p : ℕ) (E : Type) := TBasis ⊕ GBasis p ⊕ E

/-- Split the physical characters from the extra characters. -/
def physicalSplit (p : ℕ) (E : Type) :
    (GermBasis p E →₀ ℤ) ≃ₗ[ℤ] (TBasis →₀ ℤ) × ((GBasis p ⊕ E) →₀ ℤ) :=
  Finsupp.sumFinsuppLEquivProdFinsupp ℤ

/-- Split the extra characters into matrix and equation characters. -/
def extraSplit (p : ℕ) (E : Type) :
    ((GBasis p ⊕ E) →₀ ℤ) ≃ₗ[ℤ] Wt p × (E →₀ ℤ) :=
  Finsupp.sumFinsuppLEquivProdFinsupp ℤ

/-- Restriction to the plane torus and the ordinary scalar torus. -/
def germPhysical (p : ℕ) (E : Type) : (GermBasis p E →₀ ℤ) →+ (TBasis →₀ ℤ) :=
  (AddMonoidHom.fst _ _).comp (physicalSplit p E).toLinearMap.toAddMonoidHom

/-- A matrix coordinate has its original physical degree and the
character prescribed by the matrix model, with no equation character. -/
def germWeights (a b : ℕ) (E : Type) (v : YCoord (a+b+1) → TBasis →₀ ℤ)
    (y : YCoord (a+b+1)) : GermBasis (a+b+1) E →₀ ℤ :=
  (physicalSplit _ E).symm (v y, (extraSplit _ E).symm (wY a b y, 0))

/-- The extra weight of the equation with index `i` is its own unit
vector. Equal physical characters therefore cause no identification. -/
def germNormal (p : ℕ) (n : E → TBasis →₀ ℤ) (i : E) : GermBasis p E →₀ ℤ :=
  (physicalSplit p E).symm (n i, (extraSplit p E).symm (0, Finsupp.single i 1))

/-- The matrix character restricts to the specified physical weight. -/
theorem germPhysical_weight (a b : ℕ) (E : Type) (v : YCoord (a+b+1) → TBasis →₀ ℤ)
    (i : YCoord (a+b+1)) :
    germPhysical _ E (germWeights a b E v i) = v i := by
  unfold germWeights
  exact congrArg Prod.fst ((physicalSplit _ E).apply_symm_apply _)

/-- Each equation restricts to its own physical weight. -/
theorem germPhysical_normal (p : ℕ) (n : E → TBasis →₀ ℤ) (i : E) :
    germPhysical p E (germNormal p n i) = n i := by
  unfold germNormal
  exact congrArg Prod.fst ((physicalSplit p E).apply_symm_apply _)

/-- Both the physical grading and the matrix grading preserve the
scheme tangent cone, so their joint grading also preserves it. -/
theorem germWeights_homogeneous (a b : ℕ) (E : Type)
    (v : YCoord (a+b+1) → TBasis →₀ ℤ)
    (hJ : IsHomogeneousIdeal v (tangentConeIdeal (Yideal a b))) :
    IsHomogeneousIdeal (germWeights a b E v) (tangentConeIdeal (Yideal a b)) := by
  let e := physicalSplit (a+b+1) E
  let ρ := (AddMonoidHom.snd _ _).comp e.toLinearMap.toAddMonoidHom
  let ι : Wt (a+b+1) →+ ((GBasis (a+b+1) ⊕ E) →₀ ℤ) :=
    ((extraSplit _ E).symm.toLinearMap.toAddMonoidHom).comp (AddMonoidHom.inl _ _)
  apply homogeneous_common _ (germPhysical _ E) ρ (fun _ _ x y => e.injective (Prod.ext x y))
  · simpa only [germPhysical_weight] using hJ
  have eq : (fun y => ρ (germWeights a b E v y)) = fun y => ι (wY a b y) := by
    funext y
    exact congrArg Prod.snd (e.apply_symm_apply _)
  rw [eq]
  exact isHomogeneousIdeal_comp _ ι _
    (isHomogeneousIdeal_tangentConeIdeal_self _ _ (Yideal_homogeneous a b))

/-- The positive grading used for finite Hilbert numerators is the
original degree, even when the extra matrix characters admit negative
exponents. -/
theorem germWeights_positive (a b : ℕ) (E : Type)
    (v : YCoord (a+b+1) → TBasis →₀ ℤ) (hv : ∀ i, v i .deg = 1) :
    IsPositiveGrading (germWeights a b E v) := by
  refine ⟨(Finsupp.applyAddHom TBasis.deg).comp (germPhysical _ E), fun y => ?_⟩
  change 0 < germPhysical _ E (germWeights a b E v y) .deg
  rw [germPhysical_weight, hv]
  exact zero_lt_one


variable {μ ν lam : YoungDiagram} [Fintype E]
  {A : TangentCoordinates μ ν lam} {v : YCoord (a+b+1) → TBasis →₀ ℤ}
  {n : E → TBasis →₀ ℤ}

/-- A stabilized presentation at the two residual ranks consists of a
graded identification after adjoining polynomial variables, with their
dimension and weight balances. Here `v` gives the weights on the matrix
model and `n` lists the remaining linear equations. All weights are for
the plane and ordinary scalar action. -/
def StabilizedGerm (A : TangentCoordinates μ ν lam) (a b : ℕ)
    (v : YCoord (a+b+1) → TBasis →₀ ℤ) (n : E → TBasis →₀ ℤ) : Prop :=
  (∀ i, v i .deg = 1) ∧ IsHomogeneousIdeal v (tangentConeIdeal (Yideal a b)) ∧
  ∃ (S F : Type) (_ : Fintype S) (_ : Fintype F)
    (wS : S → TBasis →₀ ℤ) (wF : F → TBasis →₀ ℤ),
    (∀ i, wS i .deg = 1) ∧ (∀ i, wF i .deg = 1) ∧
    Fintype.card F + ((a+b+1)^2+1) = Fintype.card S + 2*lam.size ∧
    Finset.univ.val.map A.weight + Finset.univ.val.map wS =
      Finset.univ.val.map v + Finset.univ.val.map wF + Finset.univ.val.map n ∧
    ∃ e : (MvPolynomial (A.Coord ⊕ S) ℂ ⧸ A.coneIdeal.map (rename Sum.inl)) ≃ₐ[ℂ]
      (MvPolynomial (YCoord (a+b+1) ⊕ F) ℂ ⧸
        (tangentConeIdeal (Yideal a b)).map (rename Sum.inl)),
      IsEquivariant (Sum.elim A.weight wS) (Sum.elim v wF) e

/-- Counting the two ambient coordinate sets determines the exact
number of linear factors needed in the positivity bound. -/
theorem StabilizedGerm.count (h : StabilizedGerm A a b v n)
    (hs : lam.size = μ.size + ν.size) :
    Fintype.card E + ((a+b+1)^2+1) = 2*lam.size := by
  obtain ⟨_, _, S, F, _, _, _, _, _, _, hd, hbal, _⟩ := h
  have hc := congrArg Multiset.card hbal
  simp [ambient_card A hs, matrix_coord_card] at hc
  omega

/-- The matrix and independent equation characters on the ambient
cone give the matrix K-polynomial times one Euler factor for each
equation. The physical restriction is part of the statement. -/
def GermGrading {B : TangentCoordinates μ ν lam} (a b : ℕ)
    (v : YCoord (a+b+1) → TBasis →₀ ℤ) (n : E → TBasis →₀ ℤ)
    (D : ConeGrading B (GermBasis (a+b+1) E)) : Prop :=
  D.physical = germPhysical (a+b+1) E ∧
    kPoly D.weight B.coneIdeal = altSumM (Finset.univ.val.map (germNormal (a+b+1) n))
      (kPoly (germWeights a b E v) (tangentConeIdeal (Yideal a b)))

/-- **Construction of the refined torus on the original tangent cone.**
For positive ranks, the stabilized quotient identification suffices.
The proof cancels the extra affine coordinates, using the separating
matrix grading to identify the free directions of the matrix cone. -/
theorem StabilizedGerm.grading (h : StabilizedGerm A a b v n)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ (B : TangentCoordinates μ ν lam) (D : ConeGrading B (GermBasis (a+b+1) E)),
      GermGrading a b v n D := by
  classical
  obtain ⟨hv, hJ, S, F, _, _, wS, wF, hs, hf, _, hbal, e, he⟩ := h
  have hn {x : TBasis →₀ ℤ} (hx : x .deg = 1) : x ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨P⟩ := GrMaps.nonempty_of_equiv
    (show ∀ i, Sum.elim A.weight wS i ≠ 0 from
      Sum.rec (fun i => hn (A.degree i)) (fun i => hn (hs i)))
    (show ∀ i, Sum.elim v wF i ≠ 0 from
      Sum.rec (fun i => hn (hv i)) (fun i => hn (hf i)))
    (isHomogeneousIdeal_map_rename_inl _ _ _ hJ) e he
  refine grading_of_stabilized_cone A wS wF v _ .U P hs hf hv (no_linear_form_Y ha hb)
    (wY a b) (wY_injective a hb)
    (isHomogeneousIdeal_tangentConeIdeal_self _ _ (Yideal_homogeneous a b))
    (germPhysical _ E) (fun x => (physicalSplit _ E).symm (x,0)) ?_
    (germWeights a b E v) (germPhysical_weight a b E v)
    (germWeights_homogeneous a b E v hJ) (Finset.univ.val.map (germNormal (a+b+1) n)) ?_
  · intro x
    exact congrArg Prod.fst ((physicalSplit _ E).apply_symm_apply (x,0))
  · simpa only [Multiset.map_map, Function.comp_def, germPhysical_normal] using hbal

end SymFun.HookRibbon.Characters
