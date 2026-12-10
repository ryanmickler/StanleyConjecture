import StanleyConj.GeoKTheory
import StanleyConj.GeoKPolyFinite
import StanleyConj.GeoStatements
import StanleyConj.GeoPLemmas
import StanleyConj.GeoNLemmas

/-!
# Theorem 2: the walls for the `K`-polynomials of `𝒩` and `𝒫`

The walls of the `K`-polynomials of the varieties `𝒩` and `𝒫` (`GeoVarieties.lean`): the
definitions of this file, and the theorems (KW1) to (KW4) listed below, which are proved in
`GeoKWallsLattice.lean`, `GeoKWallsPivot.lean` and `GeoKWallsReverse.lean`. They are
`stanley/hidden_structure_2/positivity_notes.md` §17, Proposition 17.3, in the notation of
`geo_section_draft.tex` (`𝒩` = `Λ`, `𝒫` = `D`, `t_ij = row_i + col_j`). Here `Γ = Wt n` is the
weight group of `GeoVarieties.lean`, free on `row_i`, `col_j` and `β`.

"Modulo `1 - e^{v}`" is the image under a homomorphism `projW v e : Γ → Γ` with kernel `ℤ v`,
`x ↦ x - x_e · v`, for a basis element `e` on which `v` has coefficient `1`. The `K`-polynomials
are taken as elements of `SymFrac` (`kSumAt ρ w I = Σ_γ 𝒦_γ e^{ρ γ}`), where `e^γ ↦ expW γ` is
injective on Laurent polynomials. Let the cross of the box `(a, c)` be the boxes `(i, j)` with
`i = a` or `j = c`.

* (KW1) `kwall_N_lattice`: modulo `1 - e^{t_ac}`,
  `𝒦(𝒩) = ∏_{(i,j) ∉ cross} (1 - e^{t_ij}) ∏_{(i,j) ∈ cross} (1 - e^{β - t_ij})`, the product over
  the coordinates eliminated on the slice `A_ac = 1` (`elimN`).
* (KW2) `kwall_P_lattice`: the same for `𝒫` with the factor `1 - e^{-hookLp}` of `B_p` (`elimP`).
* (KW3) `kwall_P_pivot`: modulo `1 - e^{hookLp}`, `𝒦(𝒫) = (1 - e^{β}) ∏_{i,j} (1 - e^{t_ij})`.
* (KW4) `kwall_N_reverse`, `kwall_P_reverse`, for `n = m + 1 ≥ 3`: modulo `1 - e^{t_ac - β}`,
  `𝒦(𝒩_n) = ∏_{cross} (1 - e^{t_ij}) · 𝒦(𝒩_{n-1})`, and the same for `𝒫`, with `𝒩_{n-1}`, `𝒫_{n-1}`
  for the lattice without row `a` and column `c` (`skipW`).

(KW1) and (KW2) are in `GeoKWallsLattice.lean`, (KW3) in `GeoKWallsPivot.lean` and (KW4) in
`GeoKWallsReverse.lean`.

Proofs in `positivity_notes.md`: Lemma 17.1 (`kPush_slice`) at the coordinate `A_ac` (KW1, KW2),
`B_p` (KW3), and the entry `B_ca` dual to `A_ac` (KW4). Then: the slice is the graph of a
polynomial map over the `n² - 1` free coordinates (`kPoly_ker_graph`; for `𝒫` the injectivity
uses the graph points with `adj(B)_ac ≠ 0`). The slice at `B_p = 1` is `{A = adj(B), det B = 0}`,
mapped by `(A, B) ↦ (A - adj(B), B)` (`hilb_map_algEquiv`) onto a complete intersection
(`kPoly_sup_span`). For (KW4), Lemma 12.2 of `positivity_notes.md` (an automorphism of the slice
space onto `ℂ^{2(n-1)} × {0} × 𝒩_{n-1}`) with (K2), (K3), (K1).

**Sources.**
* `positivity_notes.md` §17 (final, 6 December 2026): ours and unpublished.
* `geo_section_draft.tex` (version of 5 December 2026), the draft section "Stanley
  non-negativity via geometry" for `wall_factorization_2.tex`. The file is in
  `stanley/.claude/worktrees/subdivision-content-extraction-5ccead/hidden_structure_2/`. It is
  ours and unpublished.
-/

open MvPolynomial

namespace Geo

noncomputable section

variable {n : ℕ}

/-- `x ↦ x - x_e · v`. For `v` with coefficient `1` on `e` its kernel is `ℤ v`. -/
def projW (v : Wt n) (e : GBasis n) : Wt n →+ Wt n where
  toFun x := x - x e • v
  map_zero' := by simp
  map_add' x y := by
    simp only [Finsupp.add_apply, add_smul]
    abel

/-- The variables of the lattice of size `m` as variables of the lattice of size `m + 1` without
row `a` and column `c`. -/
def skipBasis {m : ℕ} (a c : Fin (m + 1)) : GBasis m → GBasis (m + 1)
  | .row i => .row (a.succAbove i)
  | .col j => .col (c.succAbove j)
  | .beta => .beta

/-- The embedding of the weight group `Wt m` into `Wt (m + 1)` that sends `row_i` to
`row_{a.succAbove i}`, `col_j` to `col_{c.succAbove j}` and `β` to `β`. Its image is spanned by the
basis elements other than `row_a` and `col_c`. -/
def skipW {m : ℕ} (a c : Fin (m + 1)) : Wt m →+ Wt (m + 1) :=
  Finsupp.mapDomain.addMonoidHom (skipBasis a c)

/-- The image `Σ_γ 𝒦_γ e^{ρ γ}` in `SymFrac` of the `K`-polynomial `𝒦` of `I` for the weights `w`,
under a homomorphism `ρ` of weight groups, where `e^{ρ γ}` is `expW (ρ γ)`. -/
def kSumAt {n' : ℕ} (ρ : Wt n →+ Wt n') {σ : Type*} [Fintype σ] [DecidableEq σ]
    (w : σ → Wt n) (I : Ideal (MvPolynomial σ ℂ)) : SymFrac n' :=
  ∑ᶠ γ, (kPoly w I γ : SymFrac n') * expW (ρ γ)

/-- The coordinates of `𝕍` eliminated on the slice `A_ac = 1` of `𝒩`: `A_ij` with `(i, j)` outside
the cross and `B_ji` with `(i, j)` in the cross. -/
def elimN (a c : Fin n) : Finset (NCoord n) :=
  Finset.univ.filter fun m => (match m with
    | .A i j => !(decide (i = a) || decide (j = c))
    | .B j i => decide (i = a) || decide (j = c)) = true

/-- The coordinates of `𝕍'` eliminated on the slice `A_ac = 1` of `𝒫`: those of `elimN` and `B_p`. -/
def elimP (a c : Fin n) : Finset (Coord n) :=
  Finset.univ.filter fun m => (match m with
    | .A i j => !(decide (i = a) || decide (j = c))
    | .B j i => decide (i = a) || decide (j = c)
    | .Bp => true) = true

end

end Geo
