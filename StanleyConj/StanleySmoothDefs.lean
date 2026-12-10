import StanleyConj.GenKTT
import StanleyConj.UnionConjectures

/-!
# Stanley's Conjecture 8.5 from smoothness: the statements

This file states the statements used to derive Stanley's Conjecture 8.5 from smoothness of the
union correspondence at `I_T`. The Jack statements (`StanleySmoothJack.lean`) use no form of
Claim K. The Macdonald statements (`StanleySmoothMac.lean`) use the weak form of Claim K at the
triple.

**Sources.** All are ours and unpublished, in `stanley/hidden_structure_2/`:
`stanley85_from_smoothness_note.tex` (version of 9 December 2026, not refereed);
`positivity_s85_from_smoothness_for_lean.md` (version of 9 December 2026), called the report;
`positivity_notes.md` (version of 10 December 2026), called the notes, §§59 and 72.

* `StatementS`, statement (S) of notes 59.2: if `c^λ_{μν} = 1`, the union correspondence `𝔏` is
  smooth at `I_T`, in the form `KTT.SmoothAtDim`: the tangent cone is linearly isomorphic to an
  affine space.
* `StatementW`, statement (W) of notes 59.2 (`d₊(T) = N`), in the language of Theorem 1.2 of
  `stanley_sums_note.tex` (`StanleySum.DegenerationClass`): at a smooth point, every set `A` of
  boxes with `c_A ≠ 0` has `N = |λ|` elements. The tangent space at a smooth point has the weights
  `-L_b` for `b ∈ A` and `U_b` for `b ∉ A`, so `d₊(T) = 2N - |A|` (report §2), and (W) is
  `|A| = N`.
* `normalWts A` and `KTCLinear μ ν lam A`: the `K`-polynomial of `TC_T` is that of `V_T` times
  `∏_{b∈A} (1 - e^{U_b + σ}) ∏_{b∉A} (1 - e^{-L_b + σ})`, with `σ` the weight of the total degree.
* `ClaimKWeakAt Q μ ν lam`, the weak form of Claim K at `T` (report §8): `G_T · 𝒦(V_T)` is a sign
  times a monomial `q^i t^j` times `𝒦(TC_T)`, at `u = q`, `v = 1/t`. `UnionMac` (Claim K, union
  note eq. (2.2)) gives it with the sign `(-1)^N` and the monomial `macMono`.
* `MacAtZero`: the Macdonald coefficient `⟨J_μ J_ν, J_λ⟩_{q,t}` is regular at `q = t = 0`, with
  the value `c^λ_{μν}`. Proved as `macAtZero` in `MacAtZero.lean` (Gram–Schmidt at `q = t = 0`,
  where the Macdonald form becomes Hall's form, which is anisotropic over `ℚ`, and
  `P_λ(x; 0, 0) = s_λ`).
-/

open MvPolynomial SymFun StanleyDiagram

namespace UnionCorr

namespace StanleySmooth

open StanleySum KTT

noncomputable section

/-- **(S)** (`positivity_notes.md` 59.2): if `c^λ_{μν} = 1`, then `𝔏` is smooth at `I_T`, in the
form `SmoothAtDim`: the tangent cone is linearly isomorphic to an affine space. -/
def StatementS : Prop :=
  ∀ μ ν lam : YoungDiagram, lrCoeff μ ν lam = 1 → ∃ d, SmoothAtDim (μ, ν, lam) d

/-- **(W)** (`positivity_notes.md` 59.2, `d₊(T) = N`), in the language of Theorem 1.2 of
`stanley_sums_note.tex`: for every triple with `|λ| = |μ| + |ν|`, if `𝔏` is smooth at `I_T`, every
set `A` of boxes with `c_A ≠ 0` in a `DegenerationClass` has `|λ|` elements. -/
def StatementW : Prop :=
  ∀ (μ ν lam : YoungDiagram) (c : Finset (Box μ ν lam) → ℕ), lam.size = μ.size + ν.size →
    (∃ d, SmoothAtDim (μ, ν, lam) d) → DegenerationClass μ ν lam c →
      ∀ A : Finset (Box μ ν lam), c A ≠ 0 → A.card = lam.size

/-- The weights of the normal space of `Λ_A` in `V_T`, with the total degree: `U_b + σ` for
`b ∈ A` and `-L_b + σ` for `b ∉ A`. Here `Λ_A ⊂ V_T` is the coordinate subspace
`{u_b = 0 (b ∈ A), l_b = 0 (b ∉ A)}` of Theorem 1.2 of `stanley_sums_note.tex`, and `σ` is the
weight of the total degree. -/
def normalWts {μ ν lam : YoungDiagram} (A : Finset (Box μ ν lam)) : Multiset (TBasis →₀ ℤ) :=
  A.val.map (fun b => addDeg (boxU b)) + Aᶜ.val.map (fun b => addDeg (-boxL b))

/-- `𝒦(TC_T) = 𝒦(V_T) · ∏_{b∈A} (1 - e^{U_b + σ}) ∏_{b∉A} (1 - e^{-L_b + σ})`, in the chart space
and the grading by `𝕋` and the total degree. -/
def KTCLinear (μ ν lam : YoungDiagram) (A : Finset (Box μ ν lam)) : Prop :=
  kTC μ ν lam = altSumM (normalWts A) (kTS μ ν lam)

/-- **The weak form of Claim K at `T`** (report §8): `G_T · 𝒦(V_T) = ε q^i t^j 𝒦(TC_T)` for a
sign `ε` and integers `i`, `j`. Here `G_T = ⟨J_μ J_ν, J_λ⟩_{q,t}` is computed from the family `Q`
(`macPair`; `Q` is not required to be a Macdonald family), and the `K`-polynomials are evaluated
at `e^{ε₁} = q`, `e^{ε₂} = 1/t` (`kEval macQ macT⁻¹`). -/
def ClaimKWeakAt (Q : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : Prop :=
  ∃ ε i j : ℤ, (ε = 1 ∨ ε = -1) ∧
    macPair macQ macT Q μ ν lam * kEval macQ macT⁻¹ (kTS μ ν lam) =
      (ε : QQt) * macQ ^ i * macT ^ j * kEval macQ macT⁻¹ (kTC μ ν lam)

/-- **The Macdonald coefficient at `q = t = 0`** (proved as `macAtZero`, `MacAtZero.lean`):
`⟨J_μ J_ν, J_λ⟩_{q,t} = p/r` with polynomials `p`, `r` in `q`, `t`, `r(0, 0) ≠ 0` and
`p(0, 0) = c^λ_{μν} r(0, 0)`. -/
def MacAtZero : Prop :=
  ∀ Q : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT Q → ∀ μ ν lam : YoungDiagram,
    ∃ p r : MvPolynomial (Fin 2) ℚ, constantCoeff r ≠ 0 ∧
      macPair macQ macT Q μ ν lam * algebraMap (MvPolynomial (Fin 2) ℚ) QQt r =
        algebraMap (MvPolynomial (Fin 2) ℚ) QQt p ∧
      constantCoeff p = lrCoeff μ ν lam * constantCoeff r

end

end StanleySmooth

end UnionCorr
