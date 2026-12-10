import StanleyConj.ZetaLink
import StanleyConj.GeoPolynomials

/-!
# The main theorem of `wall_factorization_2.tex` for `ν = (2, 1^k)`: definitions and statement

Defines the Macdonald analogues of the exterior factor, the observer factor and the lattice
polynomial `P^Mac`, and states the main theorem of `wall_factorization_2.tex` for `ν = (2, 1^k)` as
the proposition `MacLink`: at every L-shaped triple `T`, the Macdonald coefficient `g_T` is the
product of the exterior factor `F_T`, the observer factor `O` and `P^Mac`, at the values of the
dictionary. `MacLink` is the Macdonald form of `JackLink` (`ZetaLink.lean`).

**Sources.** `wall_factorization_2.tex` (version of 7 December 2026): Theorem 5.6 (`thm:main`)
with Proposition 2.24 (`prop:dictionary`), Definition 2.19 (`def:F`), Definition 2.38 (`def:Un`)
and the observer factor (§2.10.6, `subsec:observervars`), and Lemma 4.17 (`lem:residues`) for the
lattice sum. The note is ours and unpublished. The statement `MacLink` was checked exactly by
`checks/wall_main_statement_check.sage` on all 1257 L-shaped triples with `|λ| ≤ 14`, at the example
`E_3` of the note, and at the staircases `T_2`, `T_3`, `T_4` (log
`checks/wall_main_statement_check.log`). That check is evidence only.

* `gMacF`, `UnFn`, `PMacF`: the lattice sum `g_n` (`lem:residues`), `U_n` and
  `P^Mac = U_n (κ^{-(n-1)} g_n (1 - κ^{n-1} ∏_i ξ_i C_i) - (1 - κ^n ∏_i ξ_i C_i))` at values in a
  field. `Geo.gMac`, `Geo.Un`, `Geo.PMac` (`GeoPolynomials.lean`) are these at the generators of
  `SymFrac n`.
* `zetaRowQ`, `zetaColQ`: the dictionary (`prop:dictionary`) `ξ_a = q^{γ_a} t^{-τ_a}`,
  `C_b = q^{1-γ_b} t^{ϱ_b}`, with the papers' `γ_a = c_a + 1`, `τ_a = f_a + 1`, `ϱ_b = ℓ_b + 1` for
  the 0-based `compCol`, `firstRow`, `lastRow` of `ZetaDefs.lean`. They differ from the images of
  `row a`, `col b` under `zetaHom` by `t^{∓1}`, which changes no `ξ_i C_j` and no `C_i/C_j`.
* `extProdMac`, `obsMac`: the exterior factor `F_T` (`def:F`) and the observer factor
  `O = (1 - q)(1 - t) ∏_{i=1}^{C-2} h^L_ν(b_i)`, with Macdonald hooks and the states of `extProdJ`,
  `obsJ` (`ZetaLink.lean`).
* `MacLink`, **the main theorem** (`thm:main`): `g_T = F_T · O · P^Mac` at every L-shaped triple,
  at the values of the dictionary and `κ = t/q`.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

namespace Zeta

noncomputable section

open Classical

section Field

variable {F : Type*} [Field F]

/-- **The lattice sum at values in a field** (`lem:residues`):
`g_n(ξ, C; κ) = Σ_j ∏_i (1 - κ ξ_i C_j)/(1 - ξ_i C_j) · ∏_{i ≠ j} (1 - κ C_i/C_j)/(1 - C_i/C_j)`. -/
def gMacF (n : ℕ) (ξ C : Fin n → F) (κ : F) : F :=
  ∑ j : Fin n, (∏ i : Fin n, (1 - κ * (ξ i * C j)) / (1 - ξ i * C j)) *
    ∏ i ∈ Finset.univ.erase j, (1 - κ * C i / C j) / (1 - C i / C j)

/-- `U_n(ξ, C) = ∏_{i ≥ j} (1 - ξ_i C_j) ∏_{i < j} (1 - (ξ_i C_j)⁻¹)` (`def:Un`). -/
def UnFn (n : ℕ) (ξ C : Fin n → F) : F :=
  ∏ b : Fin n × Fin n, if b.2 ≤ b.1 then 1 - ξ b.1 * C b.2 else 1 - (ξ b.1 * C b.2)⁻¹

/-- `P^Mac(ξ, C; κ) = U_n (κ^{-(n-1)} g_n (1 - κ^{n-1} ∏_i ξ_i C_i) - (1 - κ^n ∏_i ξ_i C_i))`. -/
def PMacF (n : ℕ) (ξ C : Fin n → F) (κ : F) : F :=
  UnFn n ξ C * (κ⁻¹ ^ (n - 1) * gMacF n ξ C κ * (1 - κ ^ (n - 1) * ∏ i : Fin n, ξ i * C i) -
    (1 - κ ^ n * ∏ i : Fin n, ξ i * C i))

end Field

variable (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)

/-- **The row variable of the dictionary** (`prop:dictionary`): `ξ_a = q^{c_a + 1} t^{-(f_a + 1)}`. -/
def zetaRowQ (a : Fin n) : QQt :=
  macQ ^ ((compCol μ lam hn a : ℤ) + 1) * macT ^ (-(firstRow μ lam hn a + 1))

/-- **The column variable of the dictionary** (`prop:dictionary`): `C_b = q^{-c_b} t^{ℓ_b + 1}`. -/
def zetaColQ (b : Fin n) : QQt :=
  macQ ^ (-(compCol μ lam hn b : ℤ)) * macT ^ (lastRow μ lam hn b + 1)

/-- **`F_T`**, the Macdonald exterior factor (`def:F`): the product of the Macdonald hooks of the
exterior boxes in the states of `extProdJ` (a box of `λ` has the hook of the opposite state). -/
def extProdMac (k : ℕ) : QQt :=
  (∏ c ∈ μ.cells \ coreMu μ lam hn,
      if stateUMu μ lam c then macUpper macQ macT μ c else macLower macQ macT μ c) *
  (∏ c ∈ lam.cells \ coreLam μ lam hn,
      if stateULam μ lam hn c then macLower macQ macT lam c else macUpper macQ macT lam c) *
  (∏ r ∈ nuExt μ lam hn k,
      if k - r < v0 μ lam hn - 1 then macUpper macQ macT (hook21 k) (r, 0)
      else macLower macQ macT (hook21 k) (r, 0))

/-- **`O`**, the Macdonald observer factor: `(1 - q)(1 - t) ∏_{i=1}^{C-2} h^L_ν(b_i)`, with
`C - 2 = n - 3` and `b_i` the box `(nuBRow i, 0)` of `ν = (2, 1^k)`. -/
def obsMac (k : ℕ) : QQt :=
  (1 - macQ) * (1 - macT) *
    ∏ i ∈ Finset.Icc 1 (n - 3), macLower macQ macT (hook21 k) (nuBRow μ lam hn k i, 0)

/-- **The main theorem of `wall_factorization_2.tex`** (`thm:main`), the Macdonald form of
`JackLink`: at every L-shaped triple, `g_T = F_T · O · P^Mac` at the values of the dictionary and
`κ = t/q`. -/
def MacLink : Prop :=
  ∀ Q : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT Q →
    ∀ (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n), LShaped μ lam k →
      macPair macQ macT Q μ (hook21 k) lam =
        extProdMac μ lam hn k * obsMac μ lam hn k *
          PMacF n (zetaRowQ μ lam hn) (zetaColQ μ lam hn) (macT / macQ)

end

end Zeta

end UnionCorr
