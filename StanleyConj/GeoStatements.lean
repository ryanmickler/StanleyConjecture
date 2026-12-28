import StanleyConj.GeoPolynomials
import StanleyConj.GeoSplit

/-!
# Window nonnegativity for `ν = (2, 1^k)`: statements

States the results of the geometric part of the proof of Stanley's Conjecture 8.3 for
`ν = (2, 1^k)`: the nonnegativity of the multidegrees `𝒞(𝒫)` and `𝒞(𝒩)` and of the polynomial
`P_C`, the walls of the `K`-polynomials, and the conjectural identifications of the Macdonald
polynomials with `K`-polynomials. The notation is that of `geo_section_draft.tex` (called the
draft below), and the same results in the notation of `window_nonnegativity.tex` are listed in the
Sources paragraph.

The results of the geometric part, with the file where each is stated:

* **Theorem 1** (nonnegativity, for the multidegree): `classP_nonneg` and `classN_nonneg`. This
  is the draft's Theorem `geo:thm:main` for the classes `𝒞(𝒫)`, `𝒞(𝒩)` themselves, without
  the identification of the classes with `P_C`, `W_C`. Its proof in the draft uses
  Prop. `geo:prop:degeneration`, Lemma `geo:lem:P`, Lemma `geo:lem:dims`, and the theorems of
  Knutson and Miller in `GeoExternal.lean`.
* **Theorem 2** (walls, for the `K`-polynomial): `kwall_N_lattice`, `kwall_P_lattice`
  (`GeoKWallsLattice.lean`), `kwall_P_pivot` (`GeoKWallsPivot.lean`), `kwall_N_reverse` and
  `kwall_P_reverse` (`GeoKWallsReverse.lean`), with the definitions in `GeoKWalls.lean`
  (`positivity_notes.md` §17).
* **Conjectures**, stated as propositions:
  - `MacKIdentificationP` (our second conjecture): `P^Mac = ε e^{E_W + hookLp} 𝒦(𝒫)`. It is
    proved for `n = 2` (`macKIdentificationP_two`, `GeoTwo.lean`), computed for `n = 3`, and
    open for `n ≥ 4`. `MacKIdentificationN` is the same for `W^Mac` and `𝒩`, computed for
    `n = 2, 3`.
  - `KWindowNonneg`: the `K`-polynomial form of Theorem 1 for `𝒫`. It is proved for `n = 2`
    (`kWindowNonneg_two`, `GeoTwo.lean`) and open for `n ≥ 3`. `positivity_notes.md` §11.2 gives
    formulas with nonnegative terms for `n ≤ 4` as evidence.
  - Our first conjecture, `𝔤_T = F_T 𝒪 P^Mac` (the main theorem of
    `wall_factorization_2.tex`), is stated as `MacLink` (`Hook21MacDefs.lean`).
  - `JackIdentification`: `𝒞(𝒩) = -ε W_C` and `𝒞(𝒫) = ε P_C`. These are the draft's
    Props. `geo:prop:N` and `geo:prop:P`, proved there by the fixed-point formula on
    `ℙ^{n-1} × ℙ^{n-1}`. That proof needs vector bundles and equivariant localization, and the
    pair is stated here as a hypothesis. The second, `𝒞(𝒫) = ε P_C`, is proved
    for `n ≥ 2` by walls instead (`classP_eq_eps_PC`, `GeoIdentification.lean`).

Here `ε = (-1)^{C(n,2)}` (`eps`), and `n = C + 1`.

**Sources.** All are ours and unpublished.
* `geo_section_draft.tex` (version of 5 December 2026), the draft section "Stanley non-negativity
  via geometry" for `wall_factorization_2.tex`: Theorem `geo:thm:main`, Propositions `geo:prop:N`,
  `geo:prop:P`, `geo:prop:degeneration`, Lemmas `geo:lem:P`, `geo:lem:dims`, `geo:lem:chamber`.
* `window_nonnegativity.tex` (draft of 5 December 2026): Theorem 1.3 (`thm:main`), Definition 1.1,
  Remark 9.2 and Proposition 9.1.
* `positivity_notes.md`: §17 (walls) and §11.2.
-/

open MvPolynomial

namespace Geo

noncomputable section

variable {n : ℕ}

/-- `ε = (-1)^{C(n,2)}`. -/
def eps (n : ℕ) : ℤ := (-1) ^ n.choose 2

/-- The hook of a coordinate of `𝕍`. -/
def hookOfN (m : NCoord n) : Wt n := hookOf m.toCoord

/-- The positive coordinates of `𝕍`. -/
def isPlusN (m : NCoord n) : Bool := isPlus m.toCoord

/-! ## Theorem 1: nonnegativity of the multidegrees -/

/-- **Theorem 1 (i)** (draft Thm. `geo:thm:main`(i), for `𝒞(𝒫)`). `ε 𝒞(𝒫)` is a combination,
with coefficients in `ℕ`, of products of the hooks of `C(n+1,2) - 1` positive coordinates and of
`C(n,2) + 2` negative coordinates of `𝕍'`. The hooks of distinct coordinates are distinct (draft
Lemma `geo:lem:chamber`), so these are products of distinct hooks of positive coordinates and of
distinct hooks of negative coordinates.
Proved for `n ≥ 2` as `classP_nonneg` in `GeoTheorem1.lean`. -/
def ClassPNonneg (n : ℕ) : Prop :=
  ∃ c : Finset (Coord n) × Finset (Coord n) → ℕ,
    (∀ p, c p ≠ 0 → (∀ m ∈ p.1, isPlus m = true) ∧ (∀ m ∈ p.2, isPlus m = false) ∧
      p.1.card = (n + 1).choose 2 - 1 ∧ p.2.card = n.choose 2 + 2) ∧
    (eps n : ℚ) • classP n =
      ∑ p : Finset (Coord n) × Finset (Coord n),
        (c p : ℚ) • ((∏ m ∈ p.1, lin (hookOf m)) * ∏ m ∈ p.2, lin (hookOf m))

/-- **Theorem 1 (ii)** (draft Thm. `geo:thm:main`(ii), for `𝒞(𝒩)`). `-ε 𝒞(𝒩)` is a combination,
with coefficients in `ℕ`, of products of the hooks of `C(n+1,2) - 1` positive coordinates and of
`C(n,2) + 1` negative coordinates of `𝕍`. Proved for `n ≥ 2` as `classN_nonneg` in
`GeoTheorem1.lean`. -/
def ClassNNonneg (n : ℕ) : Prop :=
  ∃ c : Finset (NCoord n) × Finset (NCoord n) → ℕ,
    (∀ p, c p ≠ 0 → (∀ m ∈ p.1, isPlusN m = true) ∧ (∀ m ∈ p.2, isPlusN m = false) ∧
      p.1.card = (n + 1).choose 2 - 1 ∧ p.2.card = n.choose 2 + 1) ∧
    (-(eps n : ℚ)) • classN n =
      ∑ p : Finset (NCoord n) × Finset (NCoord n),
        (c p : ℚ) • ((∏ m ∈ p.1, lin (hookOfN m)) * ∏ m ∈ p.2, lin (hookOfN m))

/-! ## The identification with `W_C` and `P_C` (Jack) -/

/-- **Hypothesis** (draft Props. `geo:prop:N`, `geo:prop:P`, proved there by the fixed-point
formula): `𝒞(𝒩) = -ε W_C` and `𝒞(𝒫) = ε P_C`. The second equation is
proved for `n ≥ 2` as `classP_eq_eps_PC` (`GeoIdentification.lean`). -/
def JackIdentification (n : ℕ) : Prop :=
  algebraMap _ (SymFrac n) (classN n) = -(eps n : SymFrac n) * WC n ∧
    algebraMap _ (SymFrac n) (classP n) = (eps n : SymFrac n) * PC n

/-- Theorem `geo:thm:main`(i) of the draft for the polynomial `P_C`: `P_C` is a combination, with
coefficients in `ℕ`, of the products of Theorem 1 (i). It follows from `ClassPNonneg` and
`JackIdentification` (`PC_nonneg_of_jackIdentification`, `GeoTheorem1.lean`). It is proved for
`n ≥ 2` as `PC_nonneg` (`GeoIdentification.lean`). -/
def PCNonneg (n : ℕ) : Prop :=
  ∃ c : Finset (Coord n) × Finset (Coord n) → ℕ,
    (∀ p, c p ≠ 0 → (∀ m ∈ p.1, isPlus m = true) ∧ (∀ m ∈ p.2, isPlus m = false) ∧
      p.1.card = (n + 1).choose 2 - 1 ∧ p.2.card = n.choose 2 + 2) ∧
    PC n = algebraMap _ (SymFrac n) (∑ p : Finset (Coord n) × Finset (Coord n),
        (c p : ℚ) • ((∏ m ∈ p.1, lin (hookOf m)) * ∏ m ∈ p.2, lin (hookOf m)))

/-! ## The `K`-polynomial (Macdonald) -/

/-- The `K`-polynomial of `I` as an element of `SymFrac n`: `∑_γ 𝒦_γ e^γ`. -/
def kSum {σ : Type*} [Fintype σ] [DecidableEq σ] (w : σ → Wt n)
    (I : Ideal (MvPolynomial σ ℂ)) : SymFrac n :=
  ∑ᶠ γ, (kPoly w I γ : SymFrac n) * expW γ

/-- `E_W = ∑_{i < j} hookU i j + ∑_i hookL i i`, with the upper and lower hooks of the lattice
boxes of `GeoVarieties.lean`. Then `e^{-E_W}` is the monomial `m_W` of the draft. -/
def EW (n : ℕ) : Wt n :=
  ∑ b ∈ Finset.univ.filter (fun b : Fin n × Fin n => b.1 < b.2), hookU b.1 b.2 +
    ∑ i : Fin n, hookL i i

/-- **Conjecture** (our second conjecture, `window_nonnegativity.tex` Remark 9.2):
`P^Mac = ε e^{E_W + hookLp} 𝒦(𝒫)`. It is proved for `n = 2` as `macKIdentificationP_two`
(`GeoTwo.lean`) and computed for `n = 3`. -/
def MacKIdentificationP (n : ℕ) : Prop :=
  PMac n = (eps n : SymFrac n) * expW (EW n + hookLp n) * kSum wP (Pideal n)

/-- **Conjecture** (the same for `𝒩`; computed for `n = 2, 3`): `W^Mac = -ε e^{E_W} 𝒦(𝒩)`. -/
def MacKIdentificationN (n : ℕ) : Prop :=
  WMac n = -(eps n : SymFrac n) * expW (EW n) * kSum wN (Nideal n)

/-- The variables of the gap counts: `ℓ_i`, `ω_j` (`ω_0` is not used), `α`, `θ`. -/
inductive GapVar (n : ℕ) where
  | ell (i : Fin n)
  | omega (j : Fin n)
  | alpha
  | theta
  deriving DecidableEq

/-- `ℓ_v + α`. -/
def gapE (v : Fin n) : GapVar n →₀ ℤ :=
  Finsupp.single (.ell v) 1 + Finsupp.single .alpha 1

/-- `ω_v + θ`. -/
def gapF (v : Fin n) : GapVar n →₀ ℤ :=
  Finsupp.single (.omega v) 1 + Finsupp.single .theta 1

/-- The image of a basis element of `Γ` in the gap variables (`window_nonnegativity.tex`
Def. 1.1): `col_j ↦ z^c_j`, `row_i ↦ -z^r_i`, `β ↦ α - θ`, where `z^c_0 = 0`,
`z^c_i - z^r_i = ℓ_i + α` and `z^r_{j-1} - z^c_j = ω_j + θ`. -/
def gapImg : GBasis n → (GapVar n →₀ ℤ)
  | .row i => (∑ v ∈ Finset.univ.filter (· ≤ i), gapE v) +
      ∑ v ∈ Finset.univ.filter (fun v : Fin n => 0 < v.val ∧ v ≤ i), gapF v
  | .col j => -(∑ v ∈ Finset.univ.filter (· < j), gapE v) -
      ∑ v ∈ Finset.univ.filter (fun v : Fin n => 0 < v.val ∧ v ≤ j), gapF v
  | .beta => Finsupp.single .alpha 1 - Finsupp.single .theta 1

/-- The linear form of `γ ∈ Γ` in the gap variables. -/
def gapForm (γ : Wt n) : GapVar n →₀ ℤ :=
  γ.sum fun b k => k • gapImg b

/-- `γ` is a nonnegative form: its coefficients in `ℓ, ω, α, θ` are nonnegative. Then `e^γ` is
`q^a t^b` with `a, b ≥ 0` at every `L`-shaped triple. -/
def IsGapNonneg (γ : Wt n) : Prop := ∀ v, 0 ≤ gapForm γ v

/-- **Conjecture** (the `K`-polynomial form of Theorem 1 for `𝒫`).
`(-1)^{n²+1} ε e^{E_W + hookLp} 𝒦(𝒫)` is a combination, with coefficients in `ℕ`, of terms
`e^E ∏_{m ∈ S} (e^{hookOf m} - 1)`. Here `E` is a nonnegative form, and `S` consists of
`C(n+1,2) - 1` positive and `C(n,2) + 2` negative coordinates. With `MacKIdentificationP` the
left side is `(-1)^{n²+1} P^Mac`. It is proved for `n = 2` as `kWindowNonneg_two` and open for
`n ≥ 3`. `positivity_notes.md` §11.2 gives formulas with nonnegative terms for `n ≤ 4` as
evidence. -/
def KWindowNonneg (n : ℕ) : Prop :=
  ∃ (s : Finset (Wt n × Finset (Coord n))) (c : Wt n × Finset (Coord n) → ℕ),
    (∀ p ∈ s, IsGapNonneg p.1 ∧
      (p.2.filter (fun m => isPlus m = true)).card = (n + 1).choose 2 - 1 ∧
      (p.2.filter (fun m => isPlus m = false)).card = n.choose 2 + 2) ∧
    (-1 : SymFrac n) ^ (n ^ 2 + 1) * (eps n : SymFrac n) * expW (EW n + hookLp n) *
        kSum wP (Pideal n) =
      ∑ p ∈ s, (c p : SymFrac n) * expW p.1 * ∏ m ∈ p.2, (expW (hookOf m) - 1)

end

end Geo
