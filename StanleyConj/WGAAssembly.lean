import StanleyConj.WGAChartStage1
import StanleyConj.WGACor44
import StanleyConj.WGAIdeal
import StanleyConj.WGAEmpty

/-!
# The window germ theorem: the assembly

This file assembles the window germ theorem from three isomorphisms. The source is
`window_germ_algebraic.tex` (`stanley/hidden_structure_2/`, numbering of the build of 8 December
2026, ours and unpublished), proof of Theorem 1.2 for `μ ≠ ∅` (after Prop. 6.1):
`gr_{(0,1)}(𝔏_T × GL_S) ≅ gr_p(Π) = gr(B) ≅ gr(A)[T_1, …, T_{2m+n}]`. In Lean the three links are
* `WGA.chartTC` (Prop. 2.4): `ℂ[LVar]/TC(𝔏_T) ≅ ℂ[AVar]/tcAt(piIdeal, p)`;
* `WGA.tcAt_aIdeal_eq_piIdeal` (Prop. 6.1 with `tcLocalIdeal`): `tcAt(piIdeal, p) = tcAt(𝔞, p)`;
* `WGA.lowFormsA` (Cor. 4.5): `ℂ[AVar]/tcAt(𝔞, p) ≅ ℂ[ACoord ⊕ Fin (2m+n)]/TC(𝒜_T)`, with the weights
  and the character of the free factor.
Their composite is `WindowGermTCwAt μ ν λ` for `(0,0) ∈ μ`; with the case `μ = ∅`
(`WGA.Empty.windowGermTCw_of_nonempty`) this gives `WGA.windowGermTCw : WGA.WindowGermTCw`.

The general lemmas: an algebra isomorphism of quotients sends the class of `f` to the class of `f`
with the images of the coordinates substituted (`algEquiv_mk_eq_aeval`); substitution preserves
weighted homogeneity (`isWeightedHomogeneous_aeval`); so `IsEquivariant` is preserved under
composition (`isEquivariant_trans`) and holds for the identity of a quotient by equal ideals.
-/

open MvPolynomial

namespace UnionCorr

noncomputable section

section IsoComp

variable {σ τ υ : Type*}

/-- An algebra isomorphism of quotients of polynomial rings sends the class of `f` to the class of
`f` with the images `g v` of the coordinates substituted. -/
theorem algEquiv_mk_eq_aeval {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)) (g : σ → MvPolynomial τ ℂ)
    (hg : ∀ v, e (Ideal.Quotient.mk I (X v)) = Ideal.Quotient.mk J (g v)) (f : MvPolynomial σ ℂ) :
    e (Ideal.Quotient.mk I f) = Ideal.Quotient.mk J (aeval g f) := by
  have h : (e : (MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)).comp
        (Ideal.Quotient.mkₐ ℂ I) = (Ideal.Quotient.mkₐ ℂ J).comp (aeval g) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.coe_coe, aeval_X]
    exact hg v
  have h2 := congrArg (fun φ : MvPolynomial σ ℂ →ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J) => φ f) h
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.coe_coe] at h2
  exact h2

/-- Substituting weighted homogeneous polynomials `g v` of weights `w v` into a weighted
homogeneous `f` of weight `m` gives a weighted homogeneous polynomial of weight `m`. -/
theorem isWeightedHomogeneous_aeval {M : Type*} [AddCommMonoid M] {w : σ → M} {w' : τ → M}
    {f : MvPolynomial σ ℂ} {m : M} (hf : IsWeightedHomogeneous w f m)
    (g : σ → MvPolynomial τ ℂ) (hg : ∀ v, IsWeightedHomogeneous w' (g v) (w v)) :
    IsWeightedHomogeneous w' (aeval g f) m := by
  classical
  rw [f.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  rw [aeval_monomial]
  have hw : Finsupp.weight w d = m := by
    by_contra h
    exact (mem_support_iff.mp hd) (hf.coeff_eq_zero d h)
  have hprod : IsWeightedHomogeneous w' (d.prod fun i k => g i ^ k) (Finsupp.weight w d) := by
    rw [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
    exact IsWeightedHomogeneous.prod _ _ _ (fun i _ => (hg i).pow (d i))
  have hC : IsWeightedHomogeneous w' (algebraMap ℂ (MvPolynomial τ ℂ) (coeff d f)) 0 :=
    isWeightedHomogeneous_C w' _
  have := hC.mul hprod
  rwa [zero_add, hw] at this

/-- The composite of two equivariant isomorphisms of quotients, `e₁` for the weights `w₁`, `w₂`
and `e₂` for `w₂`, `w₃`, is equivariant for `w₁`, `w₃`. -/
theorem isEquivariant_trans {w₁ : σ → TBasis →₀ ℤ} {w₂ : τ → TBasis →₀ ℤ} {w₃ : υ → TBasis →₀ ℤ}
    {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)} {K : Ideal (MvPolynomial υ ℂ)}
    {e₁ : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)}
    {e₂ : (MvPolynomial τ ℂ ⧸ J) ≃ₐ[ℂ] (MvPolynomial υ ℂ ⧸ K)}
    (h₁ : IsEquivariant w₁ w₂ e₁) (h₂ : IsEquivariant w₂ w₃ e₂) :
    IsEquivariant w₁ w₃ (e₁.trans e₂) := by
  choose h hh he using h₂
  intro v
  obtain ⟨g, hg, hge⟩ := h₁ v
  refine ⟨aeval h g, isWeightedHomogeneous_aeval hg h hh, ?_⟩
  rw [AlgEquiv.trans_apply, hge, algEquiv_mk_eq_aeval e₂ h he]

/-- The identity of a quotient by equal ideals is equivariant. -/
theorem isEquivariant_quotientEquivAlgOfEq {w : σ → TBasis →₀ ℤ} {I I' : Ideal (MvPolynomial σ ℂ)}
    (h : I = I') : IsEquivariant w w (Ideal.quotientEquivAlgOfEq ℂ h) := by
  intro v
  refine ⟨X v, isWeightedHomogeneous_X ℂ w v, ?_⟩
  rw [Ideal.quotientEquivAlgOfEq_mk]

end IsoComp

namespace WGA

/- Proof (source). `window_germ_algebraic.tex`, proof of Theorem 1.2 for `μ ≠ ∅`:
"By Propositions 2.4 and 6.1 and Lemma 4.2(i),
$\gr_{(0,1)}(\fL_T\times\GL_S)\cong\gr_p(\Pi)=\gr(B)\cong\gr(A)[T_1,\dots,T_{2m+n}]
=\gr_{(a_T,0)}(\cA_T\times\CC^{2m+n})$", with the degrees of the $T_i$ those of the coordinates
on $K$ (Prop. 3.2).

The Lean proof composes three isomorphisms of quotients by tangent cone ideals: `chartTC`
($\CC[\mathrm{LVar}]/\mathrm{TC}(\fL_T)\cong\CC[\mathrm{AVar}]/\mathrm{tc}_p(\Pi)$, Prop. 2.4), the
identity coming from $\mathrm{tc}_p(\Pi)=\mathrm{tc}_p(\fa)$ (Prop. 6.1 with `tcLocalIdeal`), and
`lowFormsA` ($\CC[\mathrm{AVar}]/\mathrm{tc}_p(\fa)\cong\CC[\mathrm{ACoord}\oplus\mathrm{Fin}(2m+n)]
/\mathrm{TC}(\cA_T)$, Cor. 4.5 in place of Lemma 4.2 (i), which gives the weights $L$ and the
character of the free factor). Each is equivariant for the refined weights, and equivariance is
preserved under composition (`isEquivariant_trans`). -/
/-- **The window germ theorem for one triple with `μ ≠ ∅`** (`window_germ_algebraic.tex`,
Theorem 1.2): for `μ ⊆ λ`, `(0, 0) ∈ μ` and `|λ| = |μ| + |ν|`, `WindowGermTCwAt μ ν lam` holds.
That is, there are weights `L` of total degree `0` on `2|μ| + |ν|` free variables, with the
character identity of `WindowGermTCw`, and an isomorphism, equivariant for the weights refined by
the total degree, from the ring of the tangent cone of `𝔏` at `I_T` (times the coordinates of
`GL_S`) to the ring of the tangent cone of `𝒜_T` times the free variables. -/
theorem windowGermTCwAt_of_mem (μ ν lam : YoungDiagram) (hle : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells)
    (hs : lam.size = μ.size + ν.size) : WindowGermTCwAt μ ν lam := by
  obtain ⟨e₁, -, he₁⟩ := chartTC μ ν lam hle h0
  obtain ⟨L, e₂, -, hdeg, hchar, he₂⟩ := lowFormsA μ ν lam hle h0 hs
  have hEq := tcAt_aIdeal_eq_piIdeal hle h0 hs
  exact ⟨L, (e₁.trans (Ideal.quotientEquivAlgOfEq ℂ hEq.symm)).trans e₂, hdeg, hchar,
    isEquivariant_trans (isEquivariant_trans he₁ (isEquivariant_quotientEquivAlgOfEq _)) he₂⟩

/-- **The window germ theorem** (`window_germ_algebraic.tex`, Theorem 1.2, with the weights of the
free factor): `WindowGermTCwAt μ ν lam` for every triple `T = (μ, ν; λ)` with `μ ⊆ λ` and
`|λ| = |μ| + |ν|`. The case `μ ≠ ∅` is `windowGermTCwAt_of_mem`, and
`Empty.windowGermTCw_of_nonempty` adds the case `μ = ∅` (`Empty.windowGermTCw_empty`, §7 of the
note). -/
theorem windowGermTCw : WindowGermTCw :=
  Empty.windowGermTCw_of_nonempty fun μ ν lam hle h0 hs => windowGermTCwAt_of_mem μ ν lam hle h0 hs

end WGA

end

end UnionCorr
