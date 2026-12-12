import StanleyConj.UnionFKTwoBoxCharacter
import StanleyConj.UnionFKHallComparison

/-!
# Haiman's published fibre theorem as an input to Statement F_K

We specialize the bigraded Frobenius identity at a field embedding of
`ℚ(q,t)` in `ℂ`. The Hall-pairing calculation then leaves one geometric
comparison on the union correspondence.
-/

open SymFun MacCongruence
namespace UnionCorr
open Isospectral
noncomputable section

/-- **Cited theorem.** The scheme-theoretic fibre of the isospectral Hilbert
scheme over the monomial ideal indexed by `μ` has bigraded Frobenius series
equal to the modified Macdonald function of shape `μ`.

**Source.** Mark Haiman, *Hilbert schemes, polygraphs and the Macdonald
positivity conjecture*, J. Amer. Math. Soc. 14 (2001), 941–1006,
arXiv:math/0010246v2, §3.9, pp. 22–23, equations (53), (55)–(56) and Theorem 2.
The identification of the algebra in (55) with the coordinate ring of the
scheme-theoretic fibre uses Theorem 1 (p. 19) and Proposition 3.7.3 (p. 17),
as explained immediately after (56).
https://arxiv.org/pdf/math/0010246v2#page=22

**Translation.** `fibreFrobenius` averages the labelled permutation traces
as in (53) for the specialized ordered chart algebra. Its reduced total
chart is the reduced Hilbert–Chow fibre product
(`comap_chartChowFibreIdeal_radical`). In (8)–(14), p. 6, Haiman's `x` counts
rows and his `y` counts columns. They are our `y` and `x` respectively.
Equation (55) weights row degree `r` and column degree `s` by `t^r q^s`.
Replacing `q` by `q⁻¹` gives the row weight `φ(t)` and column weight `φ(q⁻¹)`
of `(dualPlaneParameter φ)⁻¹`.

By (3)–(4), p. 5, `haimanModifiedK P μ` takes the integral form at
`(q⁻¹, t⁻¹)`, replaces each power sum `p_k` by `p_k / (1 − t⁻ᵏ)` and multiplies
by `t ^ legSum μ`. The sum of leg lengths equals Haiman's `n(μ)` since both
count pairs of cells in the same column. The hypothesis on `P` fixes the
Macdonald normalization.

**Check.** On 11 December 2026 we compared the arXiv PDF's Frobenius
series in (53), the fibre identification following (56), and Theorem 2
with this specialization. On 12 December 2026 we checked (3)–(4), (8)–(14)
and (55) against `haimanModifiedK` and `dualPlaneParameter`. The Hall pairing
and its normalization are separate Lean deductions in `UnionFKHallComparison.lean`. -/
theorem haiman2001_theorem_2_monomial_fibre (φ : QQt →+* ℂ)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ⁻¹ macT⁻¹ P) (μ : YoungDiagram) :
    fibreFrobenius μ (dualPlaneParameter φ)⁻¹ (Fin μ.size) =
      MvPolynomial.map φ (haimanModifiedK P μ) := by
  sorry

/-- Haiman's fibre-character hypothesis holds for every field embedding.
The empty, one-box and two-box identities have direct Lean proofs. In larger
degrees we apply Haiman's published character theorem. -/
theorem monomialFibreMacdonaldCharacter_of_haiman (φ : QQt →+* ℂ)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ⁻¹ macT⁻¹ P) :
    MonomialFibreMacdonaldCharacter φ P :=
  (monomialFibreMacdonaldCharacter_iff_size_ge_three φ hP).mpr
    fun μ _ => haiman2001_theorem_2_monomial_fibre φ hP μ

/-- With Haiman's fibre theorem, Statement F_K is equivalent to the
geometric Euler-restriction identity for nonempty inputs contained in a
matching-size output. This equivalence holds for any embedding of the
parameter field. The same published result supplies the two inverse
parameter specializations in the Hall-pairing proof. -/
theorem union_correspondence_k_product_iff_nested_euler (φ : QQt →+* ℂ) :
    union_correspondence_k_product_eq_macdonald_j_product ↔
      ∀ μ ν lam : YoungDiagram, μ ≠ ⊥ → ν ≠ ⊥ → lam.size = μ.size + ν.size →
        μ ≤ lam → ν ≤ lam →
        fixedUnionEulerValue μ ν lam (dualPlaneParameter φ) = φ (corrRestrK μ ν lam) := by
  obtain ⟨P, hP⟩ := macdonald1995_vi_eq_4_7_existence
  have hi := hP.macdonald1995_vi_eq_4_14_iv_inverse_parameters macQ_ne_zero macT_ne_zero
  obtain ⟨ι, hq, ht⟩ := exists_inversion
  exact union_correspondence_k_product_iff_nested_euler_of_fibre φ ι hq ht hP
    (monomialFibreMacdonaldCharacter_of_haiman φ hi)
    (monomialFibreMacdonaldCharacter_of_haiman (φ.comp ι) hi)

end
end UnionCorr
