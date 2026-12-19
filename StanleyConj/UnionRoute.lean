import StanleyConj.UnionGrojnowski

/-!
# The route from the union correspondence to Stanley's conjecture

This file states, without proofs, the route of `union_correspondence_note.tex` §10 ("the note"
below) from the union correspondence `𝔏` to Stanley's Conjecture 8.3: the Jack equality
`UnionJack` (equation (2.1) of the note), Proposition 10.1 (`UnionPositivity`), Claim D at the
fixed points (`ClaimDFixed`), the strong form of Conjecture 8.3 that they would give, and the
failure of Claim D. Claim D (`UnionDim`, `UnionConjectures.lean`) bounds by `r + s` the dimension
of the points of `𝔏_{r,s}` supported on a line. The file defines the dimensions `d_±(T)` of the
attracting and repelling cells used in these statements.

**Sources.**
* `union_correspondence_note.tex` (version of 7 December 2026), §10: Proposition 10.1,
  Corollary 10.2, Remark 10.3, Lemma 10.4, Proposition 10.5 (ours, unpublished).
* `claimD_report.md` (report of 7 December 2026, in `stanley/hidden_structure_2/`), quoted by the
  note for the failure of Claim D and for Claim D when `min(r, s) ≤ 3`.
* M. Boos and M. Bulois, *Parabolic conjugation and commuting varieties*, arXiv:1606.08840v2,
  Theorem 7.5, as quoted by the note and the report.
* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77
  (1989), Conjecture 8.3.

**Attracting and repelling cells in the charts.** Let `𝕋` be the torus with characters `ε₁`, `ε₂`
acting on the Hilbert schemes of the plane. Let `ξ = (a, b)` be a one-parameter subgroup of `𝕋`,
`ζ ↦ ξ(ζ)`, with `a > 0 > b`, positive on `ε₁` and negative on `ε₂`. A coordinate of weight
`d ε₁ + e ε₂` has the `ξ`-weight `a d + b e` (`xiWeight`). The chart of a triple is `𝕋`-stable,
and the cell `W^+_T` of the points `z` with `ξ(ζ) z → I_T` as `ζ → 0` lies in it. In the chart
it is cut out by the coordinates of `ξ`-weight `≤ 0` (`attractIdeal`). The cell `W^-_T` (limit as
`ζ → ∞`) is cut out by the coordinates of `ξ`-weight `≥ 0` (`repelIdeal`). So
`d_±(T) = dim(𝔏 ∩ W^±_T)` are Krull dimensions (`dPlus`, `dMinus`).

**Hooks with `θ`.** At `ε₁ = α`, `ε₂ = -θ` the tangent weights of a box are the upper hook
`hU_b = (arm b + 1) α + leg b · θ` and minus the lower hook `hL_b = arm b · α + (leg b + 1) θ`. The
boxes of `T` are those of `μ`, `ν` and `λ` (`Box`), and `V_T` has one basis vector of weight `hU_b`
and one of weight `-hL_b` for each.

**Statements.**
* `UnionPositivity` (Proposition 10.1 of the note): `d_+ + d_- ≥ 2N`, and if `d_+ + d_- = 2N`
  then `(-1)^{d_-} [𝔏]|_{I_T}` is a combination, with coefficients in `ℕ`, of products of
  `2N - d_+` upper hooks and `2N - d_-` lower hooks, each product over a set of basis vectors of
  `V_T`. The note proves it in an affine chart, without the family of Drinfeld and Gaitsgory. It
  is not proved here.
* `UnionPositivityWeak` (Remark 10.3 of the note, without the hypothesis on `d_±`):
  `[𝔏]|_{I_T}` is a combination, with coefficients in `ℕ`, of products of `2N` of the `4N` tangent
  weights. This does not determine the sign of `g_T`.
* `ClaimDFixed` (Claim D in the form of fixed points): `d_+(T) = d_-(T) = N` at every fixed point
  of `𝔏`. `UnionDimImpliesClaimDFixed`: Claim D in the form of lines (`UnionDim`) gives it, since
  `W^+_T` and `W^-_T` consist of subschemes supported on the two axes.
* `jack_pair_nat_combination_of_hook_products` (the strong goal): `g_T` is a combination, with
  coefficients in `ℕ`, of products of `N` upper and `N` lower Jack hooks of boxes of `μ`, `ν`, `λ`.
  `jack_pair_nat_combination_of_hook_products_implies_stanley1989_conj_8_3_nonnegativity`: it
  implies Stanley's Conjecture 8.3.
* `UnionRouteToStanley`: `UnionJack`, Proposition 10.1 and `ClaimDFixed` imply the strong goal.

**Claim D fails** (`union_correspondence_note.tex`, Lemma 10.4 and Proposition 10.5, and the
statements quoted there from the report `claimD_report.md`). None of these is proved here.
Here `𝔏_{r,s} ⊂ H_r × H_s × H_{r+s}` is the correspondence for `|μ| = r`, `|ν| = s`, and `𝔪` is
the maximal ideal of the origin of the plane.
* `PunctualLowerBound66` (Proposition 10.5 of the note): the triples of `𝔏_{6,6}` supported at the
  origin form a set of dimension at least `12`, while Claim D asks for at most `11`. The triples
  are the `𝔪`-primary components of `(f, g_1)`, `(f, g_2)`, `(f, g_1 g_2)`, with `f` of order `3`
  and `g_1`, `g_2` of order `2` (Lemma 10.4 of the note).
* `ClaimDFalse` (`¬ UnionDim`) follows: moving the support along a line adds one dimension. The
  note quotes from `claimD_report.md` the same failure for all `r, s ≥ 6`.
* `ClaimDFixedFalse` (`¬ ClaimDFixed`): the note quotes from `claimD_report.md` that `d_+ ≥ 13` and
  `d_- ≥ 12` at `T_0 = ((2,2,1,1), (2,2,1,1); (3,3,2,2,1,1))`, where `N = 12`. So `d_+ + d_- > 2N`,
  and Proposition 10.1 gives no conclusion there.
* `UnionDimSmall`: Claim D for `min(r, s) ≤ 3`, which the note quotes from `claimD_report.md`, from
  Boos and Bulois (arXiv:1606.08840v2, Theorem 7.5). Open for `min(r, s) = 4, 5`.

So `UnionRouteToStanley` remains a statement, but its hypothesis `ClaimDFixed` is reported false.
What the route gives is `UnionStanleyAtTriple` (Corollary 10.2 of the note): from `UnionJack` and
Proposition 10.1, at every triple with `d_+ + d_- = 2N` for some `ξ`, `g_T` is a combination with
coefficients in `ℕ` of products of `2N - d_+` upper and `2N - d_-` lower Jack hooks. The strong goal
`jack_pair_nat_combination_of_hook_products` remains a conjecture that the route does not reach.

**Local forms.** The same statements for the tangent cone `TC_T` in place of `𝔏`:
`d'_± = dim(TC_T ∩ V^±_T)` (`dPlusTC`, `dMinusTC`), `UnionPositivityTC`, `ClaimDFixedTC`,
`UnionRouteToStanleyTC`. The tangent cone of `𝔏 ∩ W^+_T` lies in `TC_T ∩ V^+_T` and has the
dimension of `𝔏 ∩ W^+_T`, so `d_± ≤ d'_±`. `ClaimDFixedTC` is therefore at least as strong as
`ClaimDFixed` (`ClaimDFixedTCImplies`), and it is reported false wherever `ClaimDFixed` is. The
local positivity is the degeneration of a cone in a
representation, which `GeoDegeneration.lean` proves for a cone with homogeneous coordinates; for
`TC_T` it needs coordinates on `V_T` that are homogeneous for `𝕋`, which are not constructed here.
The local statements assume that no coordinate of the chart has `ξ`-weight `0`.
-/

open MvPolynomial SymFun

namespace UnionCorr

noncomputable section

/-! ## One-parameter subgroups and cells -/

/-- The `ξ`-weight `a d + b e` of the weight `d ε₁ + e ε₂`, for `ξ = (a, b)`. -/
def xiWeight (a b : ℤ) (w : TBasis →₀ ℤ) : ℤ := a * w .e1 + b * w .e2

/-- The ideal of the attracting cell `W^+_T` in the chart: the coordinates of `ξ`-weight `≤ 0`. -/
def attractIdeal (μ ν lam : YoungDiagram) (a b : ℤ) : Ideal (MvPolynomial (TVar μ ν lam) ℂ) :=
  Ideal.span (X '' {m | xiWeight a b (wT μ ν lam m) ≤ 0})

/-- The ideal of the repelling cell `W^-_T` in the chart: the coordinates of `ξ`-weight `≥ 0`. -/
def repelIdeal (μ ν lam : YoungDiagram) (a b : ℤ) : Ideal (MvPolynomial (TVar μ ν lam) ℂ) :=
  Ideal.span (X '' {m | 0 ≤ xiWeight a b (wT μ ν lam m)})

/-- `d_+(T) = dim(𝔏 ∩ W^+_T)`. -/
def dPlus (μ ν lam : YoungDiagram) (a b : ℤ) : WithBot ℕ∞ :=
  Geo.krullDim (unionIdeal μ ν lam ⊔ attractIdeal μ ν lam a b)

/-- `d_-(T) = dim(𝔏 ∩ W^-_T)`. -/
def dMinus (μ ν lam : YoungDiagram) (a b : ℤ) : WithBot ℕ∞ :=
  Geo.krullDim (unionIdeal μ ν lam ⊔ repelIdeal μ ν lam a b)

/-- `d'_+(T) = dim(TC_T ∩ V^+_T)`. -/
def dPlusTC (μ ν lam : YoungDiagram) (a b : ℤ) : WithBot ℕ∞ :=
  Geo.krullDim (tangentConeIdeal (unionIdeal μ ν lam) ⊔ attractIdeal μ ν lam a b)

/-- `d'_-(T) = dim(TC_T ∩ V^-_T)`. -/
def dMinusTC (μ ν lam : YoungDiagram) (a b : ℤ) : WithBot ℕ∞ :=
  Geo.krullDim (tangentConeIdeal (unionIdeal μ ν lam) ⊔ repelIdeal μ ν lam a b)

/-- No coordinate of the chart has `ξ`-weight `0`. -/
def XiGeneric (μ ν lam : YoungDiagram) (a b : ℤ) : Prop :=
  ∀ m, xiWeight a b (wT μ ν lam m) ≠ 0

/-! ## Hooks -/

/-- The field `ℚ(α, θ)`. -/
abbrev AT := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- `α ∈ ℚ(α, θ)`. -/
def alphaAT : AT := algebraMap (MvPolynomial (Fin 2) ℚ) AT (X 0)

/-- `θ ∈ ℚ(α, θ)`. -/
def thetaAT : AT := algebraMap (MvPolynomial (Fin 2) ℚ) AT (X 1)

/-- The restriction to `𝕋` followed by `ε₁ = α`, `ε₂ = -θ`. -/
def evalAT : MvPolynomial TBasis ℚ →ₐ[ℚ] AT :=
  aeval fun b => match b with
    | .e1 => alphaAT
    | .e2 => -thetaAT
    | .deg => 0

/-- The restriction `[𝔏]|_{I_T}` at `ε₁ = α`, `ε₂ = -θ`: the class `[TC_T]` of the tangent cone in
`V_T`, by property (C4) of `union_correspondence_note.tex` §1 (Anderson and Fulton,
*Equivariant Cohomology in Algebraic Geometry*, §17.4, Proposition 4.1). It is `0` unless
`|λ| = |μ| + |ν|`. -/
def corrRestrAT (μ ν lam : YoungDiagram) : AT :=
  if lam.size = μ.size + ν.size then evalAT (classTC μ ν lam) / evalAT (classTS μ ν lam) else 0

/-- The boxes of `μ`, `ν` and `λ`. -/
abbrev Box (μ ν lam : YoungDiagram) : Type := Cell μ ⊕ Cell ν ⊕ Cell lam

/-- The upper hook `(arm + 1) α + leg · θ` of a box of `σ`. -/
def upperHookAT (σ : YoungDiagram) (c : ℕ × ℕ) : AT :=
  ((σ.arm c : AT) + 1) * alphaAT + (σ.leg c : AT) * thetaAT

/-- The lower hook `arm · α + (leg + 1) θ` of a box of `σ`. -/
def lowerHookAT (σ : YoungDiagram) (c : ℕ × ℕ) : AT :=
  (σ.arm c : AT) * alphaAT + ((σ.leg c : AT) + 1) * thetaAT

/-- The upper hook of a box of `T`. -/
def boxUpper {μ ν lam : YoungDiagram} : Box μ ν lam → AT
  | .inl c => upperHookAT μ c.1
  | .inr (.inl c) => upperHookAT ν c.1
  | .inr (.inr c) => upperHookAT lam c.1

/-- The lower hook of a box of `T`. -/
def boxLower {μ ν lam : YoungDiagram} : Box μ ν lam → AT
  | .inl c => lowerHookAT μ c.1
  | .inr (.inl c) => lowerHookAT ν c.1
  | .inr (.inr c) => lowerHookAT lam c.1

/-- `x` is a combination, with coefficients in `ℕ`, of products `∏_{b∈S} hU_b ∏_{b∈S'} hL_b` over
sets `S`, `S'` of boxes of `T` with `|S| = nU` and `|S'| = nL`. -/
def IsHookPositive (μ ν lam : YoungDiagram) (x : AT) (nU nL : ℕ) : Prop :=
  ∃ c : Finset (Box μ ν lam) × Finset (Box μ ν lam) → ℕ,
    (∀ S, c S ≠ 0 → S.1.card = nU ∧ S.2.card = nL) ∧
      x = ∑ S, (c S : AT) * (∏ b ∈ S.1, boxUpper b) * ∏ b ∈ S.2, boxLower b

/-! ## Proposition 10.1 and Claim D at the fixed points -/

/-- **Proposition 10.1** of `union_correspondence_note.tex` (proved there, not here). At a fixed
point `I_T` of `𝔏` with `|λ| = |μ| + |ν| = N` and for `ξ` positive on `ε₁` and negative on `ε₂`:
`d_+ + d_- ≥ 2N`, and if `d_+ + d_- = 2N` then
`(-1)^{d_-} [𝔏]|_{I_T}`, at `ε₁ = α`, `ε₂ = -θ`, is a combination with coefficients in `ℕ` of
products of `2N - d_+` upper hooks and `2N - d_-` lower hooks of boxes of `μ`, `ν`, `λ`. -/
def UnionPositivity : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → OnUnion μ ν lam →
    ∀ a b : ℤ, 0 < a → b < 0 →
      ((2 * lam.size : ℕ) : WithBot ℕ∞) ≤ dPlus μ ν lam a b + dMinus μ ν lam a b ∧
      ∀ dp dm : ℕ, dPlus μ ν lam a b = dp → dMinus μ ν lam a b = dm → dp + dm = 2 * lam.size →
        IsHookPositive μ ν lam ((-1) ^ dm * corrRestrAT μ ν lam) (2 * lam.size - dp)
          (2 * lam.size - dm)

/-- **Claim D in the form of fixed points.** At every fixed point of `𝔏` and for every `ξ`
positive on `ε₁` and negative on `ε₂`, `d_+(T) = d_-(T) = N`. Reported false
(`ClaimDFixedFalse`). -/
def ClaimDFixed : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → OnUnion μ ν lam →
    ∀ a b : ℤ, 0 < a → b < 0 →
      dPlus μ ν lam a b = (lam.size : WithBot ℕ∞) ∧ dMinus μ ν lam a b = (lam.size : WithBot ℕ∞)

/-- Claim D in the form of lines (`UnionDim`) and Proposition 10.1 (`UnionPositivity`) imply
`ClaimDFixed`: `UnionDim` gives `d_± ≤ N`, because `W^+_T` and `W^-_T` consist of subschemes
supported on the two axes, and the inequality `d_+ + d_- ≥ 2N` gives equality. Not proved. -/
def UnionDimImpliesClaimDFixed : Prop := UnionDim → UnionPositivity → ClaimDFixed

/-! ## The goal -/

/-- The Jack upper hook of a box of `T`. -/
def boxJackUpper {μ ν lam : YoungDiagram} : Box μ ν lam → RatFunc ℚ
  | .inl c => jackUpper jackAlpha μ c.1
  | .inr (.inl c) => jackUpper jackAlpha ν c.1
  | .inr (.inr c) => jackUpper jackAlpha lam c.1

/-- The Jack lower hook of a box of `T`. -/
def boxJackLower {μ ν lam : YoungDiagram} : Box μ ν lam → RatFunc ℚ
  | .inl c => jackLower jackAlpha μ c.1
  | .inr (.inl c) => jackLower jackAlpha ν c.1
  | .inr (.inr c) => jackLower jackAlpha lam c.1

/-- **The goal** (Stanley's Conjecture 8.3 in the strong form of `union_correspondence_note.tex`
§10): for every Jack family `P` and every triple with `|λ| = |μ| + |ν| = N`,
`g_T = ⟨J_μ J_ν, J_λ⟩_α` is a combination, with coefficients in `ℕ`, of products of `N` upper and
`N` lower Jack hooks of boxes of `μ`, `ν`, `λ`, each product over two sets of boxes. -/
def jack_pair_nat_combination_of_hook_products : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
      ∃ c : Finset (Box μ ν lam) × Finset (Box μ ν lam) → ℕ,
        (∀ S, c S ≠ 0 → S.1.card = lam.size ∧ S.2.card = lam.size) ∧
          jackPair jackAlpha P μ ν lam =
            ∑ S, (c S : RatFunc ℚ) * (∏ b ∈ S.1, boxJackUpper b) * ∏ b ∈ S.2, boxJackLower b

/-- The strong form `jack_pair_nat_combination_of_hook_products` implies Stanley's
Conjecture 8.3 (`stanley1989_conj_8_3_nonnegativity`). Not proved. -/
def jack_pair_nat_combination_of_hook_products_implies_stanley1989_conj_8_3_nonnegativity : Prop :=
  jack_pair_nat_combination_of_hook_products → stanley1989_conj_8_3_nonnegativity

/-- **The route** (`union_correspondence_note.tex` §10): the Jack equality `UnionJack`,
Proposition 10.1 (`UnionPositivity`) and `ClaimDFixed` imply
`jack_pair_nat_combination_of_hook_products`. Not proved. -/
def UnionRouteToStanley : Prop :=
  UnionJack → UnionPositivity → ClaimDFixed → jack_pair_nat_combination_of_hook_products

/-! ## Local forms, for the tangent cone -/

/-- **Proposition 10.1 for the tangent cone.** As `UnionPositivity`, with
`d'_± = dim(TC_T ∩ V^±_T)` in place of `d_±` and for `ξ` with no coordinate of `ξ`-weight `0`. -/
def UnionPositivityTC : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → OnUnion μ ν lam →
    ∀ a b : ℤ, 0 < a → b < 0 → XiGeneric μ ν lam a b →
      ((2 * lam.size : ℕ) : WithBot ℕ∞) ≤ dPlusTC μ ν lam a b + dMinusTC μ ν lam a b ∧
      ∀ dp dm : ℕ, dPlusTC μ ν lam a b = dp → dMinusTC μ ν lam a b = dm →
        dp + dm = 2 * lam.size →
          IsHookPositive μ ν lam ((-1) ^ dm * corrRestrAT μ ν lam) (2 * lam.size - dp)
            (2 * lam.size - dm)

/-- **Claim D for the tangent cone** (open): `d'_+(T) = d'_-(T) = N` at every fixed point of `𝔏`
and for every `ξ` positive on `ε₁`, negative on `ε₂`, with no coordinate of `ξ`-weight `0`. -/
def ClaimDFixedTC : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → OnUnion μ ν lam →
    ∀ a b : ℤ, 0 < a → b < 0 → XiGeneric μ ν lam a b →
      dPlusTC μ ν lam a b = (lam.size : WithBot ℕ∞) ∧
        dMinusTC μ ν lam a b = (lam.size : WithBot ℕ∞)

/-- Claim D for the tangent cone (`ClaimDFixedTC`) and Proposition 10.1 (`UnionPositivity`) give
`d_+(T) = d_-(T) = N` at every fixed point and for every `ξ` positive on `ε₁`, negative on `ε₂`,
with no coordinate of `ξ`-weight `0`, since `d_± ≤ d'_±`. Not proved. -/
def ClaimDFixedTCImplies : Prop :=
  ClaimDFixedTC → UnionPositivity →
    ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → OnUnion μ ν lam →
      ∀ a b : ℤ, 0 < a → b < 0 → XiGeneric μ ν lam a b →
        dPlus μ ν lam a b = (lam.size : WithBot ℕ∞) ∧ dMinus μ ν lam a b = (lam.size : WithBot ℕ∞)

/-- **The local route**: the Jack equality `UnionJack`, Proposition 10.1 for the tangent cone
(`UnionPositivityTC`) and Claim D for the tangent cone (`ClaimDFixedTC`) imply
`jack_pair_nat_combination_of_hook_products`. Not proved. Its hypothesis `ClaimDFixedTC` is
reported false wherever `ClaimDFixed` is. -/
def UnionRouteToStanleyTC : Prop :=
  UnionJack → UnionPositivityTC → ClaimDFixedTC → jack_pair_nat_combination_of_hook_products

/-! ## The counterexample to Claim D, and what the route gives -/

/-- The ideal of the points of the chart space at which all three subschemes are supported at the
origin: `X_i` and `Y_i` nilpotent for `i = 1, 2, 3`. -/
def punctualIdeal (μ ν lam : YoungDiagram) : Ideal (MvPolynomial (TVar μ ν lam) ℂ) :=
  lineIdeal μ ν lam 1 0 0 ⊔ lineIdeal μ ν lam 0 1 0

/-- **The counterexample to Claim D at `(6, 6)`**, in one chart. There are partitions `μ`, `ν`,
`λ` of sizes `6`, `6`, `12` such that, in the chart of `H_6 × H_6 × H_12` at `I_T`, the triples of
`𝔏_{6,6}` supported at the origin form a set of dimension at least `12`.
`union_correspondence_note.tex`, Proposition 10.5, proves `dim 𝔏^0_{6,6} ≥ 12` for the whole set
`𝔏^0_{6,6}` of triples supported at the origin. Not proved here. Claim D in its form at one point
allows at most `|μ| + |ν| - 1 = 11`. -/
def PunctualLowerBound66 : Prop :=
  ∃ μ ν lam : YoungDiagram, μ.size = 6 ∧ ν.size = 6 ∧ lam.size = 12 ∧
    ((12 : ℕ) : WithBot ℕ∞) ≤ Geo.krullDim (unionIdeal μ ν lam ⊔ punctualIdeal μ ν lam)

/-- **Claim D is false**: `UnionDim` fails (`union_correspondence_note.tex`, Proposition 10.5).
It follows from `PunctualLowerBound66`, since moving the support along a line adds one dimension.
Not proved here. -/
def ClaimDFalse : Prop := ¬ UnionDim

/-- **Claim D at the fixed points is false**: `ClaimDFixed` fails. At
`T_0 = ((2,2,1,1), (2,2,1,1); (3,3,2,2,1,1))`, where `N = 12`, `d_+ ≥ 13` and `d_- ≥ 12`, as
`union_correspondence_note.tex` §10 quotes from the report `claimD_report.md`. Not proved here. -/
def ClaimDFixedFalse : Prop := ¬ ClaimDFixed

/-- **Claim D for `min(|μ|, |ν|) ≤ 3`.** For every triple with `|λ| = |μ| + |ν|` and
`min(|μ|, |ν|) ≤ 3`, and every line `a x + b y + c = 0` with `(a, b) ≠ (0, 0)`, the points of `𝔏`
in the chart of `T` whose three subschemes are supported on the line form a set of dimension at
most `|μ| + |ν|`. `union_correspondence_note.tex` §10 quotes it from the report
`claimD_report.md`, which deduces it from Boos and Bulois (arXiv:1606.08840v2, Theorem 7.5). Not
proved here. Open for `min(|μ|, |ν|) = 4, 5`. -/
def UnionDimSmall : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → min μ.size ν.size ≤ 3 →
    ∀ a b c : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      Geo.krullDim (unionIdeal μ ν lam ⊔ lineIdeal μ ν lam a b c) ≤
        ((μ.size + ν.size : ℕ) : WithBot ℕ∞)

/-- **Remark 10.3** of `union_correspondence_note.tex`: at every fixed point `I_T` of `𝔏` with
`|λ| = |μ| + |ν| = N`, with no hypothesis on `d_±`, `[𝔏]|_{I_T}` at `ε₁ = α`, `ε₂ = -θ` is a
combination, with coefficients in `ℕ`, of products of `2N` of the `4N` tangent weights `hU_b` and
`-hL_b`. Not proved here. -/
def UnionPositivityWeak : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → OnUnion μ ν lam →
    ∃ c : Finset (Box μ ν lam) × Finset (Box μ ν lam) → ℕ,
      (∀ S, c S ≠ 0 → S.1.card + S.2.card = 2 * lam.size) ∧
        corrRestrAT μ ν lam =
          ∑ S, (c S : AT) * (-1) ^ S.2.card * (∏ b ∈ S.1, boxUpper b) * ∏ b ∈ S.2, boxLower b

/-- **What the route gives** (`union_correspondence_note.tex`, Corollary 10.2): the Jack equality
`UnionJack` and Proposition 10.1 (`UnionPositivity`) imply that, for every Jack family `P`, at
every triple with `|λ| = |μ| + |ν| = N`, `I_T ∈ 𝔏` and `d_+(T) + d_-(T) = 2N` for some `ξ`
positive on `ε₁` and negative on `ε₂`, `g_T` is a combination with coefficients in `ℕ` of
products of `2N - d_+` upper and `2N - d_-` lower Jack hooks of boxes of `μ`, `ν`, `λ`. Not proved
here. -/
def UnionStanleyAtTriple : Prop :=
  UnionJack → UnionPositivity →
    ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
      ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → OnUnion μ ν lam →
        ∀ a b : ℤ, 0 < a → b < 0 → ∀ dp dm : ℕ, dPlus μ ν lam a b = dp →
          dMinus μ ν lam a b = dm → dp + dm = 2 * lam.size →
            ∃ c : Finset (Box μ ν lam) × Finset (Box μ ν lam) → ℕ,
              (∀ S, c S ≠ 0 → S.1.card = 2 * lam.size - dp ∧ S.2.card = 2 * lam.size - dm) ∧
                jackPair jackAlpha P μ ν lam =
                  ∑ S, (c S : RatFunc ℚ) * (∏ b ∈ S.1, boxJackUpper b) *
                    ∏ b ∈ S.2, boxJackLower b

end

end UnionCorr
