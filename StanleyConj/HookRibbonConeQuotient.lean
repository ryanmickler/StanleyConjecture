import StanleyConj.HookRibbonPivotCoefficient
import StanleyConj.WGAAssembly

/-!
# Equivariant isomorphisms of cone coordinate rings

For the product in `bdd_hook_germ.md` at `52e4bc7`, Theorem 1, an
isomorphism of cones need only identify their coordinate rings. The
ambient polynomial rings can have different numbers of variables. We
extend `UnionCorr.Window.hilb_eq_of_isEquivariant` to an arbitrary torus
character lattice and compare the two K-polynomials by keeping track of
the excess ambient weights.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial

variable {B C L : Type} {w : B → L →₀ ℤ} {v : C → L →₀ ℤ}
  {I : Ideal (MvPolynomial B ℂ)} {J : Ideal (MvPolynomial C ℂ)}

/-- The images of the coordinate classes have representatives of
the prescribed weights. For the plane and total degree this is
`UnionCorr.IsEquivariant`. No ambient lift of the inverse is required. -/
def GradedQuotientEquiv (w : B → L →₀ ℤ) (v : C → L →₀ ℤ)
    (e : (MvPolynomial B ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial C ℂ ⧸ J)) : Prop :=
  ∀ i, ∃ g, IsWeightedHomogeneous v g (w i) ∧
    e (Ideal.Quotient.mk I (X i)) = Ideal.Quotient.mk J g

/-- The weight space in the quotient is the image of the corresponding
polynomial space. This image has dimension given by `Geo.hilb`. -/
theorem hilb_eq_finrank_map (w : B → L →₀ ℤ) (I : Ideal (MvPolynomial B ℂ)) (γ : L →₀ ℤ) :
    hilb w I γ =
      Module.finrank ℂ ((gradedPiece w γ).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap) := by
  let P := gradedPiece w γ
  let f := (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have ker : (f.comp P.subtype).ker = (I.restrictScalars ℂ).comap P.subtype := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  unfold hilb
  rw [← ker, (f.comp P.subtype).quotKerEquivRange.finrank_eq, LinearMap.range_comp,
    Submodule.range_subtype]

variable {e : (MvPolynomial B ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial C ℂ ⧸ J)}

/-- A graded isomorphism on quotient rings preserves each Hilbert
function value. To lift a homogeneous class back through the map,
take any preimage and project its representative to the given weight.
The homogeneity of the target ideal makes this independent of the lift. -/
theorem GradedQuotientEquiv.hilb_eq (h : GradedQuotientEquiv w v e)
    (hJ : IsHomogeneousIdeal v J) : hilb w I = hilb v J := by
  classical
  choose g hg eq using h
  have hφ : ∀ γ f, IsWeightedHomogeneous w f γ → IsWeightedHomogeneous v (aeval g f) γ :=
    fun _ _ hf => isWeightedHomogeneous_aeval hf g hg
  funext γ
  let P := (gradedPiece w γ).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  let Q := (gradedPiece v γ).map (Ideal.Quotient.mkₐ ℂ J).toLinearMap
  have hPQ : P.map e.toLinearEquiv.toLinearMap = Q := by
    ext z
    constructor
    · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
      exact ⟨aeval g f,hφ γ f hf,(algEquiv_mk_eq_aeval e g eq f).symm⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨x,hx⟩ := e.surjective (Ideal.Quotient.mk J q)
      obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [algEquiv_mk_eq_aeval e g eq] at hx
      have sub := hJ _ (Ideal.Quotient.eq.mp hx) γ
      rw [map_sub,KWReverse.map_weightedHomogeneousComponent w v _ hφ,
        IsWeightedHomogeneous.weightedHomogeneousComponent_same
          (show IsWeightedHomogeneous v q γ from hq)] at sub
      refine ⟨_, ⟨weightedHomogeneousComponent w γ f,
        weightedHomogeneousComponent_isWeightedHomogeneous γ f, rfl⟩, ?_⟩
      exact (algEquiv_mk_eq_aeval e g eq _).trans (Ideal.Quotient.eq.mpr sub)
  rw [hilb_eq_finrank_map,hilb_eq_finrank_map]
  exact ((e.toLinearEquiv.submoduleMap P).trans (LinearEquiv.ofEq _ _ hPQ)).finrank_eq

variable [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

/-- The excess ambient weights contribute exactly their Euler
factors, with their multiplicities. This equality takes place in
the original lattice, before specializing characters. -/
theorem GradedQuotientEquiv.kPoly_eq [DecidableEq L] (h : GradedQuotientEquiv w v e)
    (hJ : IsHomogeneousIdeal v J)
    (hw : Finset.univ.val.map v ≤ Finset.univ.val.map w) :
    kPoly w I = altSumM (Finset.univ.val.map w - Finset.univ.val.map v) (kPoly v J) := by
  classical
  rw [kPoly_eq_altSum, kPoly_eq_altSum, altSum_eq_altSumM, altSum_eq_altSumM,
    h.hilb_eq hJ, ← altSumM_add, tsub_add_cancel_of_le hw]

end SymFun.HookRibbon.Characters
