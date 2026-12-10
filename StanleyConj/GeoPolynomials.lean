import StanleyConj.GeoVarieties

/-!
# The polynomials `W_C`, `P_C`, `W^Mac`, `P^Mac`

Defines the polynomials `W_C` and `P_C` of the Jack case and their Macdonald analogues `W^Mac` and
`P^Mac`, as elements of the fraction field `SymFrac n` of `Sym(Γ) ⊗ ℚ = ℚ[row, col, β]`
(`γ ↦ linF γ`). Here `Γ = Wt n`, `t_ij = row_i + col_j`, and the hooks `hookU`, `hookL`, `hookLp`
are those of `GeoVarieties.lean`. At every L-shaped triple `T`, the Jack coefficient is
`g_T = F^J_T · O^J · P_C(T)` (`JackLink`, `ZetaLink.lean`), and the `Geo*` files prove that `P_C`
is a nonnegative combination of products of hooks.

Jack side: `𝔤^J_n` (`gJ`) is given by its residue expansion, and `W_C`, `P_C` are as in
`geo:def:PC` of `geo_section_draft.tex` (the draft below).

Macdonald side: in the same field, `expW γ` is the Laurent monomial `e^γ` with
`e^{row_i} = ζ^r_i`, `e^{col_j} = ζ^c_j`, `e^β = tonq⁻¹`, where `tonq = t/q` is the `B` of
`window_nonnegativity.tex` (renamed because `B` is a matrix here). Then `Mij i j = e^{t_ij}` is the
lattice monomial `M_ij`.

* `Un n = ∏_{i ≥ j} (1 - M_ij) ∏_{i < j} (1 - M_ij⁻¹)`;
* `gMac n` is the residue expansion of the master sum `𝔤_n` (`wall_factorization_2.tex`,
  Lemma 4.17), used here as its definition;
* `WMac n = tonq^{-(n-1)} U_n 𝔤_n` and
  `PMac n = U_n (tonq^{-(n-1)} 𝔤_n (1 - tonq^{n-1} ∏_i M_ii) - (1 - tonq^n ∏_i M_ii))`.

With the notation of the draft, `PMac n = -tonq^{-(n-1)} G^act_{*,C}`, and the main theorem of
`wall_factorization_2.tex` (Theorem 5.6) is `𝔤_T = F_T 𝒪 PMac` at an `L`-shaped triple.

**Sources.**
* `geo_section_draft.tex` (version of 5 December 2026), the draft section "Stanley non-negativity
  via geometry" for `wall_factorization_2.tex`: Definition `geo:def:PC`.
* `window_nonnegativity.tex` (draft of 5 December 2026), §9 (Macdonald form).
* `wall_factorization_2.tex` (version of 7 December 2026): Lemma 4.17 (`lem:residues`) and
  Theorem 5.6 (`thm:main`).

All three are ours and unpublished.
-/

open MvPolynomial

namespace Geo

noncomputable section

variable {n : ℕ}

/-- The fraction field of `ℚ[row, col, β]`. -/
abbrev SymFrac (n : ℕ) := FractionRing (MvPolynomial (GBasis n) ℚ)

/-- The linear form of `γ ∈ Γ`, in `SymFrac n`. -/
def linF (γ : Wt n) : SymFrac n := algebraMap _ _ (lin γ)

/-- `𝔤^J_n = ∑_j ∏_i (t_ij - β)/t_ij ∏_{j' ≠ j} (col_j - col_j' + β)/(col_j - col_j')`. -/
def gJ (n : ℕ) : SymFrac n :=
  ∑ j : Fin n, (∏ i : Fin n, linF (tt i j - bet) / linF (tt i j)) *
    ∏ j' ∈ Finset.univ.erase j, linF (col j - col j' + bet) / linF (col j - col j')

/-- `W_C = ∏_b hookU_b · 𝔤^J_n`, the product over the `n²` lattice boxes (`n = C + 1`). -/
def WC (n : ℕ) : SymFrac n :=
  (∏ b : Fin n × Fin n, linF (hookU b.1 b.2)) * gJ n

/-- `P_C = ∏_b hookU_b · (hookLp 𝔤^J_n - hookLp + β)`. -/
def PC (n : ℕ) : SymFrac n :=
  (∏ b : Fin n × Fin n, linF (hookU b.1 b.2)) *
    (linF (hookLp n) * gJ n - linF (hookLp n) + linF bet)

/-- The Laurent monomial `e^γ = ∏_b X_b^{γ_b}`. -/
def expW (γ : Wt n) : SymFrac n :=
  γ.prod fun b k => (algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) (X b)) ^ k

/-- `tonq = t/q = e^{-β}`. -/
def tonq (n : ℕ) : SymFrac n := expW (-bet)

/-- The lattice monomial `M_ij = e^{t_ij}`. -/
def Mij (i j : Fin n) : SymFrac n := expW (tt i j)

/-- `U_n = ∏_{i ≥ j} (1 - M_ij) ∏_{i < j} (1 - M_ij⁻¹)`. -/
def Un (n : ℕ) : SymFrac n :=
  ∏ b : Fin n × Fin n, if b.2 ≤ b.1 then 1 - Mij b.1 b.2 else 1 - (Mij b.1 b.2)⁻¹

/-- The residue expansion of the master sum,
`𝔤_n = ∑_j ∏_i (1 - tonq M_ij)/(1 - M_ij) ∏_{i ≠ j} (1 - tonq ζ^c_i/ζ^c_j)/(1 - ζ^c_i/ζ^c_j)`. -/
def gMac (n : ℕ) : SymFrac n :=
  ∑ j : Fin n, (∏ i : Fin n, (1 - tonq n * Mij i j) / (1 - Mij i j)) *
    ∏ i ∈ Finset.univ.erase j,
      (1 - tonq n * expW (col i) / expW (col j)) / (1 - expW (col i) / expW (col j))

/-- `W^Mac = tonq^{-(n-1)} U_n 𝔤_n`. -/
def WMac (n : ℕ) : SymFrac n := (tonq n)⁻¹ ^ (n - 1) * Un n * gMac n

/-- `P^Mac = U_n (tonq^{-(n-1)} 𝔤_n (1 - tonq^{n-1} ∏_i M_ii) - (1 - tonq^n ∏_i M_ii))`. -/
def PMac (n : ℕ) : SymFrac n :=
  Un n * ((tonq n)⁻¹ ^ (n - 1) * gMac n * (1 - tonq n ^ (n - 1) * ∏ i : Fin n, Mij i i) -
    (1 - tonq n ^ n * ∏ i : Fin n, Mij i i))

end

end Geo
