import StanleyConj.UnionChart

/-!
# Irreducibility of nested pairs in two charts

For Young diagrams `μ ⊆ λ` with `0 < |μ| < |λ|`, the set `N ⊆ U_μ × U_λ` of pairs `(z_1, z_3)`
with `I(z_3) ⊆ I(z_1)` (`nestedSet`) is irreducible. Proposition 5.2 of the window germ note
uses this input for density. The note combines Gangopadhyay, Rasul and Sebastian's theorem on
nested Hilbert schemes of a smooth projective surface with Haiman's description of the charts.
The passage from the projective plane to the charts is the note's own argument.
Mathlib has no Hilbert schemes, so that passage is not formalized. The whole is the `Prop`
`gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_chart_irreducible`, left as `sorry` in
`gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_pairs_in_charts_irreducible_holds`.

The same practice, stating a result about a Hilbert scheme in chart coordinates and leaving the
passage from the Hilbert scheme to the chart outside Lean, is followed by M. Michałek's Lean
formalizations of Hilbert schemes of points (https://www.math.uni-konstanz.de/~michalek/lean.html).

**Sources.**
* C. Gangopadhyay, P. Rasul, R. Sebastian, *Irreducibility of Some Nested Hilbert Schemes*,
  arXiv:2209.09003v2 (31 October 2023), Theorem 3.8.
* M. Haiman, *t,q-Catalan numbers and the Hilbert scheme*, Discrete Math. 193 (1998), 201–224,
  (2.1)–(2.4) and Proposition 2.1.
* `stanley/hidden_structure_2/window_germ_algebraic.tex` (version of 8 December 2026), called
  "the note" in this file: proof of Proposition 5.2 (`prop:dense`), first paragraph, and §8, inputs
  (E3) and (E6). The passage from the two theorems to the chart statement is ours and unpublished.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

/-- The set `N ⊆ U_μ × U_λ` of the window germ note (Prop. 2.3, `prop:nested`): the pairs of chart
points `(z_1, z_3)`, `z_1` a point of the chart `U_μ` and `z_3` a point of the chart `U_λ`, with
`I(z_3) ⊆ I(z_1)`. Here `I(z)` is `pointIdeal`. -/
def nestedSet (μ lam : YoungDiagram) : Set (ChartVar μ ⊕ ChartVar lam → ℂ) :=
  {z | IsChartPoint μ (z ∘ Sum.inl) ∧ IsChartPoint lam (z ∘ Sum.inr) ∧
    pointIdeal lam (z ∘ Sum.inr) ≤ pointIdeal μ (z ∘ Sum.inl)}

/-- **The set `N ⊆ U_μ × U_λ` of nested pairs is irreducible** (Gangopadhyay–Rasul–Sebastian,
Theorem 3.8, in the chart coordinates of the library). For Young diagrams `μ ≤ λ` with `(0, 0) ∈ μ`
and `|μ| < |λ|`, and polynomials `f`, `g` in the coordinates of `U_μ × U_λ`: if `f g` vanishes on
`N = nestedSet μ λ`, then `f` or `g` vanishes on `N`. For a nonempty subset of an affine space this
is the primeness of its vanishing ideal, that is, irreducibility in the Zariski topology.

Sources: Gangopadhyay–Rasul–Sebastian, arXiv:2209.09003v2, Theorem 3.8 (for a smooth projective
surface `S` and positive integers `n < m`, the nested Hilbert scheme `S^{[n,m]}` is irreducible),
and Haiman, Discrete Math. 193 (1998), Proposition 2.1 (the charts `U_μ`). The passage from these
to the Lean statement is ours and is not formalized: it applies Theorem 3.8 to `S = ℙ²` and
restricts to the open subset of pairs supported in `𝔸²` and in the charts, after conjugating `μ` and
`λ`, since the library's cell `(i, j)` is the monomial `x^j y^i`. The status, the sources as printed
and the steps of the passage are in the docstring of
`gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_pairs_in_charts_irreducible_holds`. -/
def gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_chart_irreducible : Prop :=
  ∀ μ lam : YoungDiagram, μ ≤ lam → (0, 0) ∈ μ → μ.size < lam.size →
    ∀ f g : MvPolynomial (ChartVar μ ⊕ ChartVar lam) ℂ,
      (∀ z ∈ nestedSet μ lam, eval z (f * g) = 0) →
        (∀ z ∈ nestedSet μ lam, eval z f = 0) ∨ (∀ z ∈ nestedSet μ lam, eval z g = 0)

/-- **Irreducibility of the set `N ⊆ U_μ × U_λ` of nested pairs.**

**Published:** Gangopadhyay, Rasul and Sebastian, [arXiv:2209.09003v2, Theorem 3.8](https://arxiv.org/pdf/2209.09003v2#page=8),
prove irreducibility of the nested Hilbert scheme for a smooth projective complex surface.
Haiman, [Proposition 2.1 (1998), pp. 206–207](https://math.berkeley.edu/~mhaiman/ftp/hilb-qtcat/discrete-math.pdf#page=6),
describes the affine charts on the Hilbert scheme of points of the plane.

**Ours:** The proof of Proposition 5.2 in `window_germ_algebraic.tex` (8 December 2026,
lines 716–723) restricts the result for the projective plane to the affine plane and then
to the two charts. Steps 1–5 below give the passage to primeness of the vanishing ideal
in our coordinates. The single admission includes this argument.

**Nested Hilbert schemes.** Chandranandan Gangopadhyay, Parvez Rasul, Ronnie Sebastian,
*Irreducibility of Some Nested Hilbert Schemes*, arXiv:2209.09003v2 (31 October 2023).
* Setting, §2 "Preliminaries" (TeX lines 247–250), verbatim: "Let S be a smooth projective
  surface over ℂ." For positive integers `n < m`, `S^{[n,m]}` "parametrizes nested subschemes
  ξ_n ⊂ ξ_m of S", with `ξ_i` "a finite scheme of length i".
* Theorem 3.8 (§3, PDF page 8, TeX lines 572–575), verbatim: "Let n and m be two positive
  integers such that n < m." "Then S^{[n,m,m+1]} and S^{[n,m]} are irreducible."

**Affine charts.** Mark Haiman, *t,q-Catalan numbers and the Hilbert scheme*, Discrete Math.
193 (1998), 201–224 (PDF page = printed page − 200).
* Setting, p. 206: `k` algebraically closed, of characteristic zero or greater than `n`; schemes
  identified with their sets of closed points; `Hⁿ = Hilbⁿ(A²)` the set of ideals `I ⊆ k[x,y]`
  with `dim_k(k[x,y]/I) = n`.
* (2.1), p. 206: `B_μ = {x^h y^k : (h,k) ∈ μ}`, with `h`, `k` the row and column indices of a
  cell, from zero. (2.3): `U_μ = {I ∈ Hⁿ : B_μ spans k[x,y]/I}`.
* (2.4), p. 207: `x^r y^s ≡ Σ_{(h,k)∈μ} c^{rs}_{hk}(I) x^h y^k (mod I)` defines the functions
  `c^{rs}_{hk}` on `U_μ`.
* Proposition 2.1, p. 207, verbatim: "The sets U_μ are open affine subvarieties which cover H^n."
  and "The affine coordinate ring 𝒪_{U_μ} is generated by the functions c^{rs}_{hk}".

**Lean statement.** For Young diagrams `μ ≤ λ` with `(0,0) ∈ μ` and `|μ| < |λ|`, and polynomials
`f`, `g` in the coordinates of `U_μ × U_λ`: if `f g` vanishes on `N = nestedSet μ λ`, then `f`
vanishes on `N` or `g` does.

**The passage (ours; not formalized).**
1. The library's cell `(i,j)` is the monomial `x^j y^i` (`UnionChart.lean`); Haiman's cell `(h,k)`
   is `x^h y^k`. So the library's chart for `μ` is Haiman's `U_{μ'}`, `μ'` the conjugate
   partition. Its points (`IsChartPoint μ z`) correspond bijectively to the ideals `I` for which
   the monomials of `μ` are a basis of `ℂ[x,y]/I`, by `I = pointIdeal μ z` (`chart_monomialBasis`,
   `chart_of_monomialBasis`, proved in `UnionChartBasis.lean`). The library's coordinates are the
   functions `c` of the monomials `x m_c`, `y m_c` outside `μ`; every other `c^{rs}_{hk}` is an
   entry of a product of the two matrices, hence a polynomial in them. By Proposition 2.1 the
   library's chart, as a closed subset of the affine space of its coordinates, is homeomorphic to
   `U_{μ'}` with its Zariski topology.
2. `N` is then the set of pairs `(I_1, I_Z)` with `I_1 ∈ U_{μ'}`, `I_Z ∈ U_{λ'}` and `I_Z ⊆ I_1`:
   the (closed points of the) open subset of the nested Hilbert scheme `(𝔸²)^{[|μ|,|λ|]}` lying
   over `U_{μ'} × U_{λ'}`. (`ξ_n ⊂ ξ_m` is `I_{ξ_m} ⊆ I_{ξ_n}`.)
3. `(𝔸²)^{[a,b]}` is the open subscheme of `(ℙ²)^{[a,b]}` of the nested pairs supported in `𝔸²`.
4. Theorem 3.8 with `S = ℙ²` (smooth projective over `ℂ`), `n = |μ| ≥ 1` (as `(0,0) ∈ μ`) and
   `m = |λ| > n`: `(ℙ²)^{[n,m]}` is irreducible. A nonempty open subset of an irreducible space is
   irreducible, and for a scheme of finite type over `ℂ` the set of closed points with the induced
   topology is irreducible when the scheme is. `N` is nonempty: it contains `(0,0)`, the pair of
   monomial ideals `I_λ ⊆ I_μ` (here `μ ≤ λ` is used).
5. For a nonempty subset of an affine space, irreducibility is the primeness of its vanishing
   ideal, which is the Lean form.
Differences: the sources state irreducibility of schemes; the Lean statement is the primeness of
the vanishing ideal of an explicit subset of `ℂ^{ChartVar μ ⊕ ChartVar λ}`. Every difference is
bridged by steps 1–5. The hypotheses `(0,0) ∈ μ` and `|μ| < |λ|` are those of Theorem 3.8
(`n ≥ 1`, `n < m`); `μ ≤ λ` is used only for `N ≠ ∅`.

**Check.** GRS Theorem 3.8 and §2 checked on 8 and 9 December 2026 against
the TeX source of arXiv:2209.09003v2, `Nested-Hilb-final.tex` (lines
247–250, 572–575) and the PDF (page 8); Haiman pp. 206–207 against the page images of
the journal scan. On 12 December 2026 the two PDF passages were compared with the proof of
Proposition 5.2 and the hypotheses of the chart statement above. -/
theorem gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_pairs_in_charts_irreducible_holds : gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_chart_irreducible := by
  sorry

end WGA

end UnionCorr
