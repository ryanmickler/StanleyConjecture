import StanleyConj.HookRibbonGrading
import StanleyConj.WindowTools

/-!
# The two pivot sections of the hook matrix germ

Codex, `bdd_hook_germ.md` Theorem 1 and §§3–4 (`52e4bc7`, 13 December
2026). We prove regularity of the first pivot from the open-set
definition. For the second cut we state regularity modulo the first
pivot (`VRegular`) and the identification of the scheme fibre with the
reduced circular complex (`PivotFibre`). Together these imply
`YZClassEq`, the equality of the K-polynomials of `Y_{a,b}` and
`Z_{a,b}`. Later modules prove both in all ranks:
`Circular.pivotFibre_holds` and `vRegular_of_pivotFibre`.
-/

noncomputable section

namespace SymFun.HookRibbon

open Geo UnionCorr MvPolynomial

variable {p a b : ℕ}

/-- Cutting by a regular variable leaves the same K-polynomial after
removing that variable from the ambient space and reindexing the others. -/
private theorem cut {σ τ G : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (m : σ)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I)
    (hnzd : ∀ f, X m * f ∈ I → f ∈ I) (e : τ ≃ {x : σ // x ≠ m}) :
    kPoly w I = kPoly (fun i => w (e i).val)
      ((I ⊔ Ideal.span {X m}).comap (rename fun i => (e i).val)) := by
  rw [funext (KPolyFinite.kPoly_of_nzd w hw m I hI hnzd),
    ← Window.kPoly_comap_renameEquiv e (fun i => w i.val)]
  have he : rename (R := ℂ) (fun i => (e i).val) =
      (rename (Subtype.val : {x : σ // x ≠ m} → σ)).comp (rename e) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [he]
  rfl

/-- Coordinates of the first section. The spare coordinate `Bp` stands
for `V`, with the weight inherited from `wY a b`. -/
def omitU (p : ℕ) : Coord p ≃ {i : YCoord p // i ≠ .U} where
  toFun
    | .A i j => ⟨.A i j, nofun⟩
    | .B j i => ⟨.B j i, nofun⟩
    | .Bp => ⟨.V, nofun⟩
  invFun
    | ⟨.A i j, _⟩ => .A i j
    | ⟨.B j i, _⟩ => .B j i
    | ⟨.U, h⟩ => (h rfl).elim
    | ⟨.V, _⟩ => .Bp
  left_inv i := by cases i <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | _, h⟩ <;> first | rfl | exact (h rfl).elim

/-- Removing `V` leaves precisely the two matrices of `NCoord`. -/
def omitV (p : ℕ) : NCoord p ≃ {i : Coord p // i ≠ .Bp} where
  toFun
    | .A i j => ⟨.A i j, nofun⟩
    | .B j i => ⟨.B j i, nofun⟩
  invFun
    | ⟨.A i j, _⟩ => .A i j
    | ⟨.B j i, _⟩ => .B j i
    | ⟨.Bp, h⟩ => (h rfl).elim
  left_inv i := by cases i <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _, h⟩ <;> first | rfl | exact (h rfl).elim

/-- The ideal in `A,B,V` of the scheme section `U=0` of `Y`. -/
def sectionU (a b : ℕ) : Ideal (MvPolynomial (Coord (a+b+1)) ℂ) :=
  (Yideal a b ⊔ Ideal.span {X .U}).comap (rename fun i => (omitU _ i).val)

/-- Weights of the remaining variables after setting `U=0`. -/
def wSectionU (a b : ℕ) (i : Coord (a+b+1)) : Wt (a+b+1) := wY a b (omitU _ i).val

/-- The second pivot is a nonzerodivisor on the first scheme section. This is the second regularity
statement of Codex, `bdd_hook_germ.md`, §4. It holds in all ranks, by `vRegular_of_pivotFibre`
(`HookRibbonPivotRadical`) and `Circular.pivotFibre_holds`. -/
def VRegular (a b : ℕ) : Prop :=
  ∀ f, X Coord.Bp * f ∈ sectionU a b → f ∈ sectionU a b

/-- The twice contracted ideal is the vanishing ideal of the rank-bounded circular complex.
This includes reducedness of the scheme fibre (Codex, `bdd_hook_germ.md`, Theorem 1 and
§§3–4). It is proved in all ranks as `Circular.pivotFibre_holds` in
`HookRibbonPrefixSignatureTransfer`. -/
def PivotFibre (a b : ℕ) : Prop :=
  (sectionU a b ⊔ Ideal.span {X .Bp}).comap (rename NCoord.toCoord) = Zideal a b

/-- On the defining open set `U` is invertible. Thus multiplication by
`U` is injective modulo the vanishing ideal of that open set. -/
theorem U_regular (f : MvPolynomial (YCoord (a+b+1)) ℂ)
    (hf : X .U * f ∈ Yideal a b) : f ∈ Yideal a b := by
  rw [Yideal, mem_vanishingIdeal_iff] at hf ⊢
  intro z hz
  have he := hf z hz
  rw [_root_.map_mul, aeval_X] at he
  exact (mul_eq_zero.mp he).resolve_left (left_ne_zero_of_mul hz.1)

/-- The first pivot section preserves the K-polynomial for all ranks. -/
theorem kPoly_sectionU (a b : ℕ) :
    kPoly (wY a b) (Yideal a b) = kPoly (wSectionU a b) (sectionU a b) :=
  cut _ (wY_positive a b) .U _ (Yideal_homogeneous a b) U_regular (omitU _)

/-- Contracting a homogeneous ideal after adjoining a variable preserves
homogeneity for the restricted weights. -/
private theorem cut_homogeneous {σ τ G : Type*} [DecidableEq G]
    (w : σ → G →₀ ℤ) (m : σ) (I : Ideal (MvPolynomial σ ℂ))
    (hI : IsHomogeneousIdeal w I) (f : τ → σ) :
    IsHomogeneousIdeal (fun i => w (f i)) ((I ⊔ Ideal.span {X m}).comap (rename f)) :=
  KPolyFinite.isHomogeneousIdeal_comap_rename f w _
    (KPolyFinite.isHomogeneousIdeal_sup_span w hI (isWeightedHomogeneous_X ℂ w m))

/-- The first scheme section is homogeneous for the restricted grading. -/
theorem sectionU_homogeneous (a b : ℕ) : IsHomogeneousIdeal (wSectionU a b) (sectionU a b) :=
  cut_homogeneous (wY a b) .U _ (Yideal_homogeneous a b) (fun i => (omitU _ i).val)

/-- `YZClassEq` follows from regularity of `V` after cutting by `U` and the
scheme-theoretic identification of the fibre. The last reindexing uses
the weights of `Aᵢⱼ` and `Bⱼᵢ` in `Geo.wN`. -/
theorem yzClassEq_of_pivots (hv : VRegular a b) (hf : PivotFibre a b) : YZClassEq a b := by
  obtain ⟨χ,hχ⟩ := wY_positive a b
  have hw : IsPositiveGrading (wSectionU a b) := ⟨χ, fun i => hχ (omitU _ i).val⟩
  have hcoord : (fun i => (omitV (a+b+1) i).val) = NCoord.toCoord := by
    funext i
    cases i <;> rfl
  have hwt : (fun i => wSectionU a b (omitV _ i).val) = wN := by
    funext i
    cases i <;> rfl
  unfold PivotFibre at hf
  rw [YZClassEq, kPoly_sectionU, cut _ hw .Bp _ (sectionU_homogeneous a b) hv (omitV _),
    hwt, hcoord, hf]

/-- The multigraded K-polynomial of the ordinary tangent cone equals
that of `Z` under the two remaining scheme hypotheses. -/
theorem kPoly_tangentCone_Y_eq_Z (hv : VRegular a b) (hf : PivotFibre a b) :
    kPoly (wY a b) (tangentConeIdeal (Yideal a b)) = kPoly wN (Zideal a b) :=
  (kPoly_tangentCone_Y a b).trans (yzClassEq_of_pivots hv hf)

end SymFun.HookRibbon
