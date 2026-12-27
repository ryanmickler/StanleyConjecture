import StanleyConj.HookRibbonConeBasis
import StanleyConj.HookRibbonConeIntrinsic
import StanleyConj.SmoothHornInduction

/-!
# Refined nonnegativity for every multiplicity-one triple

The smoothness theorem of `notes/stanley_8_5/smoothness_and_8_5.md`,
§§3–4 (11 December 2026), gives a linear tangent cone in chart
coordinates. We transfer that statement to the ambient tangent space
and select polynomial coordinates for an arbitrary torus preserving
the cone. The proof applies to every triple with Littlewood–Richardson
coefficient one. It needs no matrix model or interval hypothesis.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial

variable {μ ν lam : YoungDiagram} {L σ : Type} {d : ℕ}

/-- A map between cone rings given by linear forms remains linear
under composition, by homogeneous substitution. -/
theorem linear_trans {B C H : Type} {I : Ideal (MvPolynomial B ℂ)}
    {J : Ideal (MvPolynomial C ℂ)} {K : Ideal (MvPolynomial H ℂ)}
    {e : (MvPolynomial B ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial C ℂ ⧸ J)}
    {φ : (MvPolynomial C ℂ ⧸ J) ≃ₐ[ℂ] (MvPolynomial H ℂ ⧸ K)}
    (he : IsLinearIso e) (hφ : IsLinearIso φ) : IsLinearIso (e.trans φ) := by
  choose g hg eq using hφ
  intro i
  obtain ⟨q,hq,hi⟩ := he i
  refine ⟨aeval g q, ?_, ?_⟩
  · exact isWeightedHomogeneous_aeval (w := (1 : C → ℕ)) (w' := (1 : H → ℕ)) hq g hg
  · rw [AlgEquiv.trans_apply, hi, algEquiv_mk_eq_aeval φ g eq]

/-- Smoothness in chart coordinates gives a linear polynomial presentation
of the same dimension in the ambient tangent space. Both sets of
coordinates have total degree one. -/
theorem linear_of_smoothAtDim (A : TangentCoordinates μ ν lam)
    (hs : KTT.SmoothAtDim (μ,ν,lam) d) :
    ∃ e : (MvPolynomial A.Coord ℂ ⧸ A.coneIdeal) ≃ₐ[ℂ]
      (MvPolynomial (Fin d) ℂ ⧸ (⊥ : Ideal (MvPolynomial (Fin d) ℂ))), IsLinearIso e := by
  obtain ⟨φ,hφ⟩ := hs
  obtain ⟨e,he⟩ := A.cone_equiv
  have h : GradedQuotientEquiv (wT' μ ν lam) A.weight e := he
  refine ⟨e.symm.trans φ, linear_trans ?_ hφ⟩
  intro i
  obtain ⟨q,hq,hi⟩ := h.symm A.homogeneous i
  refine ⟨q,?_,hi⟩
  intro m hm
  have hw : ∀ j, (Finsupp.applyAddHom TBasis.deg) (wT' μ ν lam j) = 1 :=
    refineW_deg _ (wT_deg μ ν lam)
  obtain ⟨j,rfl⟩ := exists_variable_of_degree_one hw (A.degree i) (hq hm)
  rw [show (1 : TVar μ ν lam → ℕ) = fun _ => 1 from rfl, weight_one_eq_degree,
    Finsupp.degree_single]

variable {A : TangentCoordinates μ ν lam} [Fintype σ]

/-- **Refined nonnegativity at a smooth point.** Suppose the union
correspondence is smooth of dimension twice the output size.
For any grading and any list of torus directions in which each
ambient character has exponents of one weak sign, the equivariant
coefficient has a positive normalization of order `2|λ|`. -/
theorem torusCoefficient_positive_of_smoothAtDim (D : ConeGrading A L)
    (u : (L →₀ ℤ) →+ (σ → ℤ)) (ι : Fin 2 ↪ σ)
    (hs : KTT.SmoothAtDim (μ,ν,lam) (2*lam.size))
    (ho : ∀ i, Oriented (u (D.weight i))) :
    PositiveNormalization lam.size (torusCoefficient D (planeMap ι) u) := by
  obtain ⟨_,he⟩ := linear_of_smoothAtDim A hs
  obtain ⟨H,inst,j,φ,hd,hφ⟩ := graded_polynomial_of_linear D.weight D.homogeneous he
  exact torusCoefficient_positive_of_polynomial D u ι (D.weight ∘ j) hd
    (fun i => coneDegree_weight D (j i)) hφ ho

/-- **Refined nonnegativity at multiplicity one.** The theorem applies
to arbitrary shapes, including all hook positions. The only conditions
on the torus directions are the weak sign inequalities for each
ambient coordinate. Smoothness follows from the multiplicity-one
theorem, and the grading of the polynomial quotient follows from
the action on the ambient tangent space. -/
theorem torusCoefficient_positive_of_lrCoeff_one (D : ConeGrading A L)
    (u : (L →₀ ℤ) →+ (σ → ℤ)) (ι : Fin 2 ↪ σ) (hc : _root_.lrCoeff μ ν lam = 1)
    (ho : ∀ i, Oriented (u (D.weight i))) :
    PositiveNormalization lam.size (torusCoefficient D (planeMap ι) u) :=
  torusCoefficient_positive_of_smoothAtDim D u ι (StanleySmooth.Horn.smoothAtDim_of_one hc) ho

end SymFun.HookRibbon.Characters
