import StanleyConj.UnionConjectures
import StanleyConj.GeoStatements
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Statements with no Hilbert scheme in them: (E1)–(E4)

This file states four facts, (E1)–(E4), with no Hilbert scheme in them: the ideal of a pair of
commuting matrices with a cyclic vector of a given shape, the Hilbert–Burch chart, the formula for
`g_T` at the staircase triple and the explicit sum for `T = (321, 22; 4321)`.

**Sources.** Both are ours and unpublished, in `stanley/hidden_structure_2/`:
`germ_theorem_note.tex`, called the germ note, and
`union_correspondence_note.tex` (version of 7 December 2026), called the union note.

* **(E1)** (`ChartNuIdentities`; germ note Lemma 4.1 and Steps 1–2 of the proof of Theorem 1.1,
  refereed). Commuting `n × n` matrices `X`, `Y` and a vector `v` for which `v, Yv, …, Y^{n-2}v, Xv`
  are a basis. The ideal `I = {f : f(X, Y) = 0}` then has the basis `1, y, …, y^{n-2}, x` of
  `ℂ[x, y]/I`, and it is `(q(y - e) - ab, ψ(y) - bq, q² - tq - aψ¹(y))` with `q = x - p(y)`,
  `deg p ≤ n - 3`, `ψ` monic of degree `n - 1`, `ψ¹ = (ψ - ψ(e))/(y - e)`, `ψ(e) = bt`. With
  `A = X - p(Y)`, `B = Y - e`: `AB = ab`, `bA = (-1)^{n-1} adj(B)`, `det B = (-1)^{n+1} a b²`,
  `t = tr A`, and `z ψ(z + e) = χ_B(z) - χ_B(0)`, where `χ_B(z) = det(z - B)`.
* **(E2)** (`HilbertBurchChart`, `NestedCommuting`; germ note Lemmas 2.1 and 3.1, refereed). With
  `n = m + 1`, the `n × m` matrices `E`, `E'` (`E e_k = e_k`, `E' e_k = e_{k+1}`), a constant
  `n × m` matrix `C`, `M_C = yE - xE' + C`, `g_i(C) = (-1)^{m+i}` times the minor of `M_C` without
  row `i`, and `I_C = (g_0(C), …, g_m(C))`:
  - the monomials of degree `< m` are a basis of `ℂ[x, y]/I_C`;
  - an ideal `I_Z ⊂ I_C` of colength `n(n+1)/2` on which the classes of the `g_i(C)` are linearly
    independent gives commuting matrices `X`, `Y` of `x`, `y` on `I_C/I_Z` in the basis `g_i(C)`,
    and `C = XE' - YE`;
  - conversely, commuting `X`, `Y` and `C = XE' - YE` give the well-defined homomorphism
    `I_C → ℂ^n`, `g_i ↦ e_i`, of `ℂ[x, y]`-modules, whose kernel has colength `n(n+1)/2`, and on
    the quotient `x` and `y` act by `X` and `Y`.
* **(E3)** (`StaircaseMac`, a statement for `ν = (2, 1^k)`, in `UnionGerm.lean`; checked
  exactly for `n = 3, 4`, a conjecture for `n ≥ 5`). At the
  staircase triple `T_n = (δ_{n-1}, (2, 1^{n-2}); δ_n)`,
  `G_T = (-1)^N · ∏_{b∈μ,ν} q^{arm b} ∏_{b∈λ} t^{leg b + 1} · 𝒦(𝒫_n) · (1 - q) ∏_{k=1}^{n-2} (1 - t^{-k})`,
  where `𝒦(𝒫_n)` is specialized by `t_ij ↦ u^{i-j+1} v^{-(i-j)}`, `β ↦ uv`, then `u = q`, `v = 1/t`.
  It is Conjecture 2 at `T_n` with the staircase theorem and `𝒦(Y_n) = 𝒦(𝒫_n)`.
* **(E4)** (`Case2Jack`; union note Computation 9.4, eq. (9.3), verified over `ℚ`; numbers of the
  merged version of 7 December 2026). For `T = (321, 22; 4321)`,
  `g_T = 4α² Σ_S ∏_{S' ≠ S} w_{S'} / ∏_{i<j} (w_{S △ {i,j}} - w_S)`, the sums and products over the
  subsets of `{1, …, 6}` of even size, with `w_S = κ - Σ_{i∈S} e_i` at `κ = 4α + 3`,
  `e_i = ρ_i (α + 1)`, `ρ = (1/2, 1/2, 1/2, 3/2, 3/2, 5/2)`. Some denominators vanish at these
  values, so the sum is taken for independent `κ, e_1, …, e_6`, where it is a polynomial, and the
  polynomial is evaluated.
-/

open MvPolynomial SymFun Geo Matrix

namespace UnionCorr

noncomputable section

/-- `x ∈ ℂ[x, y]`. -/
abbrev px : Plane := X 0

/-- `y ∈ ℂ[x, y]`. -/
abbrev py : Plane := X 1

/-- A polynomial in one variable as a polynomial in `y`. -/
def ofY (p : Polynomial ℂ) : Plane := Polynomial.aeval py p

/-! ## (E1) -/

/-- **(E1)** (`germ_theorem_note.tex`, Lemma 4.1 and the identities (5.2), (5.3) of the proof of
Theorem 1.1). Let `n ≥ 2` and let `X`, `Y` be commuting `n × n` matrices and `v` a vector such
that `v, Yv, …, Y^{n-2}v, Xv` are linearly independent. Then there are `e, a, b, t ∈ ℂ` and
polynomials `p`, `ψ` with `deg p ≤ n - 3`, `ψ` monic of degree `n - 1` and `ψ(e) = bt`, such that,
with `q = x - p(y)` and `ψ¹ = (ψ - ψ(e))/(y - e)`, the set `{f : f(X, Y) = 0}` is the ideal
`(q(y - e) - ab, ψ(y) - bq, q² - tq - aψ¹(y))`. Moreover, with `A = X - p(Y)` and `B = Y - e`:
`AB = ab`, `bA = (-1)^{n-1} adj(B)`, `det B = (-1)^{n+1} a b²`, `t = tr A`, and
`z ψ(z + e) = χ_B(z) - χ_B(0)`, where `χ_B` is the characteristic polynomial of `B`. -/
def ChartNuIdentities : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (X Y : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ), X * Y = Y * X →
    LinearIndependent ℂ (fun i : Fin n => if (i : ℕ) < n - 1 then (Y ^ (i : ℕ)) *ᵥ v else X *ᵥ v) →
      ∃ (e a b t : ℂ) (p ψ : Polynomial ℂ),
        p.degree < ((n - 2 : ℕ) : WithBot ℕ) ∧ ψ.Monic ∧ ψ.natDegree = n - 1 ∧
        ψ.eval e = b * t ∧
        ((Ideal.span {(px - ofY p) * (py - C e) - C (a * b),
            ofY ψ - C b * (px - ofY p),
            (px - ofY p) ^ 2 - C t * (px - ofY p) -
              C a * ofY ((ψ - Polynomial.C (ψ.eval e)) /ₘ (Polynomial.X - Polynomial.C e))} :
            Ideal Plane) : Set Plane) = {f | evalPair X Y f = 0} ∧
        (X - Polynomial.aeval Y p) * (Y - e • 1) = (a * b) • 1 ∧
        b • (X - Polynomial.aeval Y p) = (-1 : ℂ) ^ (n - 1) • (Y - e • 1).adjugate ∧
        (Y - e • 1).det = (-1) ^ (n + 1) * a * b ^ 2 ∧
        t = (X - Polynomial.aeval Y p).trace ∧
        Polynomial.X * ψ.comp (Polynomial.X + Polynomial.C e) =
          (Y - e • 1).charpoly - Polynomial.C ((Y - e • 1).charpoly.eval 0)

/-! ## (E2) -/

/-- `E`: `E e_k = e_k`. -/
def hbE (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) ℂ := fun i k => if (i : ℕ) = k then 1 else 0

/-- `E'`: `E' e_k = e_{k+1}`. -/
def hbE' (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) ℂ := fun i k => if (i : ℕ) = k + 1 then 1 else 0

/-- The Hilbert–Burch matrix `M_C = yE - xE' + C`. -/
def hbMat {m : ℕ} (C' : Matrix (Fin (m + 1)) (Fin m) ℂ) : Matrix (Fin (m + 1)) (Fin m) Plane :=
  fun i k => py * MvPolynomial.C (hbE m i k) - px * MvPolynomial.C (hbE' m i k) +
    MvPolynomial.C (C' i k)

/-- `g_i(C) = (-1)^{m+i}` times the minor of `M_C` without row `i`. -/
def hbGen {m : ℕ} (C' : Matrix (Fin (m + 1)) (Fin m) ℂ) (i : Fin (m + 1)) : Plane :=
  (-1) ^ (m + (i : ℕ)) * ((hbMat C').submatrix i.succAbove id).det

/-- `I_C = (g_0(C), …, g_m(C))`. -/
def hbIdeal {m : ℕ} (C' : Matrix (Fin (m + 1)) (Fin m) ℂ) : Ideal Plane :=
  Ideal.span (Set.range (hbGen C'))

/-- **(E2), germ note Lemma 2.1 (ii).** The monomials `x^a y^b` with `a + b < m` are a basis of
`ℂ[x, y]/I_C`. -/
def HilbertBurchChart : Prop :=
  ∀ (m : ℕ) (C' : Matrix (Fin (m + 1)) (Fin m) ℂ),
    LinearIndependent ℂ (fun p : {p : ℕ × ℕ // p.1 + p.2 < m} =>
        Ideal.Quotient.mk (hbIdeal C') (px ^ p.1.1 * py ^ p.1.2)) ∧
      Submodule.span ℂ (Set.range fun p : {p : ℕ × ℕ // p.1 + p.2 < m} =>
        Ideal.Quotient.mk (hbIdeal C') (px ^ p.1.1 * py ^ p.1.2)) = ⊤

/-- **(E2), germ note Lemma 3.1.** Nested pairs `I_Z ⊂ I_C` and commuting matrices. (i) From a
nested pair: if `I_Z ⊆ I_C` has colength `(m+1)(m+2)/2` and the classes of the `g_i(C)`
(`hbGen C' i`) in `ℂ[x, y]/I_Z` are linearly independent, there are commuting `X`, `Y` with
`C = XE' - YE` such that `x g_k(C) - Σ_i X_{ik} g_i(C)` and `y g_k(C) - Σ_i Y_{ik} g_i(C)` lie in
`I_Z` for every `k`. (ii) From commuting matrices with `C = XE' - YE`: the homomorphism
`Σ h_i g_i ↦ Σ h_i(X, Y) e_i` is well defined, its kernel `K` has colength `(m+1)(m+2)/2`, and `x`,
`y` act on `I_C/K` by `X`, `Y`. -/
def NestedCommuting : Prop :=
  ∀ m : ℕ,
    (∀ (C' : Matrix (Fin (m + 1)) (Fin m) ℂ) (IZ : Ideal Plane), IZ ≤ hbIdeal C' →
      Module.finrank ℂ (Plane ⧸ IZ) = (m + 1) * (m + 2) / 2 →
      LinearIndependent ℂ (fun i => Ideal.Quotient.mk IZ (hbGen C' i)) →
        ∃ X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, X * Y = Y * X ∧
          C' = X * hbE' m - Y * hbE m ∧
          ∀ k, px * hbGen C' k - ∑ i, MvPolynomial.C (X i k) * hbGen C' i ∈ IZ ∧
            py * hbGen C' k - ∑ i, MvPolynomial.C (Y i k) * hbGen C' i ∈ IZ) ∧
    (∀ X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, X * Y = Y * X →
      let C' := X * hbE' m - Y * hbE m
      let K : Set Plane := {f | ∃ h : Fin (m + 1) → Plane, f = ∑ i, h i * hbGen C' i ∧
        ∑ i, evalPair X Y (h i) *ᵥ Pi.single i 1 = 0}
      (∀ h : Fin (m + 1) → Plane, ∑ i, h i * hbGen C' i = 0 →
        ∑ i, evalPair X Y (h i) *ᵥ Pi.single i 1 = 0) ∧
      Module.finrank ℂ (Plane ⧸ Ideal.span K) = (m + 1) * (m + 2) / 2 ∧
      ∀ k, px * hbGen C' k - ∑ i, MvPolynomial.C (X i k) * hbGen C' i ∈ Ideal.span K ∧
        py * hbGen C' k - ∑ i, MvPolynomial.C (Y i k) * hbGen C' i ∈ Ideal.span K)

/-! ## (E4) -/

/-- The partition `(3, 2, 1)`. -/
def p321 : YoungDiagram := YoungDiagram.ofRowLens [3, 2, 1] (by decide)

/-- The partition `(2, 2)`. -/
def p22 : YoungDiagram := YoungDiagram.ofRowLens [2, 2] (by decide)

/-- The partition `(4, 3, 2, 1)`. -/
def p4321 : YoungDiagram := YoungDiagram.ofRowLens [4, 3, 2, 1] (by decide)

/-- The ring `ℚ[κ, e_1, …, e_6]`, with `none` for `κ`. -/
abbrev SpinRing := MvPolynomial (Option (Fin 6)) ℚ

/-- `w_S = κ - Σ_{i∈S} e_i`. -/
def wSpin (S : Finset (Fin 6)) : SpinRing := X none - ∑ i ∈ S, X (some i)

/-- The subsets of `{1, …, 6}` of even size. -/
def evenSets : Finset (Finset (Fin 6)) := Finset.univ.filter fun S => Even S.card

/-- `Σ_S ∏_{S' ≠ S} w_{S'} / ∏_{i<j} (w_{S △ {i,j}} - w_S)` over the subsets of even size, in the
fraction field of `ℚ[κ, e_1, …, e_6]`: the class of the cone over the spinor variety (union note
eq. (9.2)). -/
def spinSum : FractionRing SpinRing :=
  ∑ S ∈ evenSets,
    (∏ S' ∈ evenSets.erase S, algebraMap SpinRing _ (wSpin S')) /
      ∏ p ∈ (Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2),
        algebraMap SpinRing _ (wSpin (symmDiff S {p.1, p.2}) - wSpin S)

/-- `ρ = (1/2, 1/2, 1/2, 3/2, 3/2, 5/2)`. -/
def rhoCase2 : Fin 6 → ℚ := ![1 / 2, 1 / 2, 1 / 2, 3 / 2, 3 / 2, 5 / 2]

/-- **(E4)** (union note Computation 9.4, eq. (9.3), verified over `ℚ`). `spinSum` is a polynomial `P` in
`κ, e_1, …, e_6`, and `⟨J_{321} J_{22}, J_{4321}⟩_α = 4α² P(4α + 3, ρ_i (α + 1))`. -/
def Case2Jack : Prop :=
  ∃ P : SpinRing, algebraMap SpinRing (FractionRing SpinRing) P = spinSum ∧
    ∀ Pj : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha Pj →
      jackPair jackAlpha Pj p321 p22 p4321 =
        4 * jackAlpha ^ 2 * aeval (fun o : Option (Fin 6) => match o with
          | none => 4 * jackAlpha + 3
          | some i => (rhoCase2 i : RatFunc ℚ) * (jackAlpha + 1)) P

end

end UnionCorr
