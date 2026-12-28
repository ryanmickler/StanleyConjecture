import StanleyConj.GenTangentConeDefs
import StanleyConj.UnionGerm
import StanleyConj.UnionExplicit
import StanleyConj.UnionGrojnowskiProofs
import StanleyConj.GeoIdentification
import StanleyConj.GeoKPolyFinite
import StanleyConj.GeoInitial

/-!
# Definitions for the tangent cones at the staircase triples

This file defines the weights and the gradings used to compute the class of the tangent cone of
the union correspondence `𝔏` at the staircase triples `T_n`: the weights of the equations of the
Zariski tangent space, and the lattice of the torus of rank `2n` with the total degree. The
files `UnionYnFacts.lean`, `UnionStairWeights.lean` and `UnionStaircaseTC.lean` use them. The
general definitions `degGe`, `refineW`, `truncDim`, `altSumM`, `delta0`, `mdegF`, `vtWts` and
`addDeg` are in `GenTangentConeDefs.lean`.

**Sources.** `union_correspondence_note.tex` (version of 7 December 2026, "the note" below), §3
and Corollary 6.3 (ours, unpublished).

Notation: `δ_m` is the staircase `(m, m-1, …, 1)` (`stair m`), and `T_n` is the triple
`(δ_{n-1}, (2, 1^{n-2}); δ_n)`. `Y_n ⊂ V'_n ⊕ ℂ` is the variety of `UnionGerm.lean` (`Yideal n`),
with coordinates the entries `A_ij`, `B_ji` of two `n × n` matrices, the scalar `B_p` and `a_p`
(`YCoord n`). The torus of rank `2n` has the lattice `Wt n` with basis `row_i`, `col_j`, `β`, and
`stairHom n` sends it to the lattice of `𝕋`.

* `stairEq n`: the weights `ε₁` and `k ε₂`, `k = 1, …, n - 2`, of the equations of the Zariski
  tangent space of `𝔏` at `I_{T_n}` in `V_{T_n}` (Corollary 6.3 (ii) of the note).
* The lattice `Option (GBasis n) →₀ ℤ` of the torus of rank `2n` times the total degree, with the
  maps `someHom` (inclusion), `forgetHom` (forget the degree) and `rhoHom` (`stairHom` on the
  torus, the degree to `TBasis.deg`), and the refined weights `wYR n`, `wYT n` of `V'_n ⊕ ℂ`.
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace StairTC

/-! ## The staircase triples -/

/-- The weights `ε₁` and `k ε₂`, `k = 1, …, n - 2`, of the equations of the Zariski tangent space
of `𝔏` at `I_{T_n}` in `V_{T_n}`. -/
def stairEq (n : ℕ) : Multiset (TBasis →₀ ℤ) :=
  wt2 1 0 ::ₘ (Finset.Icc 1 (n - 2)).val.map (fun k : ℕ => wt2 0 k)

/-! ## The torus of rank `2n` with the total degree -/

/-- `Wt n → Option (GBasis n) →₀ ℤ`, the inclusion. -/
def someHom (n : ℕ) : Wt n →+ (Option (GBasis n) →₀ ℤ) := Finsupp.mapDomain.addMonoidHom some

/-- Forgetting the total degree. -/
def forgetHom (n : ℕ) : (Option (GBasis n) →₀ ℤ) →+ Wt n :=
  (Finsupp.linearCombination ℤ fun o : Option (GBasis n) =>
    o.elim (0 : Wt n) (fun b => Finsupp.single b 1)).toAddMonoidHom

/-- The homomorphism that is `stairHom n` on the lattice `Wt n` of the torus of rank `2n` and sends
the total-degree coordinate to `TBasis.deg`. -/
def rhoHom (n : ℕ) : (Option (GBasis n) →₀ ℤ) →+ (TBasis →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun o : Option (GBasis n) =>
    o.elim (Finsupp.single TBasis.deg 1) (fun b => stairHom n (Finsupp.single b 1))).toAddMonoidHom

/-- The weights of `V'_n ⊕ ℂ` for the torus of rank `2n` and the total degree. -/
def wYR (n : ℕ) : YCoord n → Option (GBasis n) →₀ ℤ :=
  refineW none (fun m => someHom n (wY m))

/-- The weights of `V'_n ⊕ ℂ` for `𝕋` through `stairHom n` and the total degree. -/
def wYT (n : ℕ) : YCoord n → TBasis →₀ ℤ :=
  refineW TBasis.deg (fun m => stairHom n (wY m))

/-- The weights of `Y_n × ℂ^{n-1}` at `T_n`, `wYL (stairHom n) (stairL n)`. -/
def wW (n : ℕ) : YCoord n ⊕ Fin (n - 1) → TBasis →₀ ℤ := wYL (stairHom n) (stairL n)

end StairTC

end

end UnionCorr
