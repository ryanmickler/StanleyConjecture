import StanleyConj.UnionChart
import StanleyConj.Conjectures

/-!
# The union correspondence: Conjectures 1 and 2 and Claim D

`stanley/hidden_structure_2/union_correspondence_note.tex` (note of 6 December 2026), stated in the
charts of `UnionChart.lean`. For a triple `T = (μ, ν; λ)` with `N = |λ| = |μ| + |ν|`:

* `g_T = ⟨J_μ J_ν, J_λ⟩_α` is `jackPair jackAlpha P μ ν lam` (the quantity of Stanley's
  Conjecture 8.3), and `G_T` is `macPair macQ macT Q μ ν lam`: the coefficient of `J_λ` in
  `J_μ J_ν` (Macdonald integral forms) times `∏_{b∈λ} (1 - q^{arm b + 1} t^{leg b})(1 - q^{arm b} t^{leg b + 1})`.
* `TC_T` is the tangent cone of `𝔏_{|μ|,|ν|}` at `I_T`, and `V_T` the tangent space of the chart.
  The class and the `K`-polynomial of `TC_T` in `V_T` are those in the chart space divided by those
  of `V_T`, so the statements of this file are multiplied by `[V_T]` or `𝒦(V_T)`
  (`UnionChart.lean`).

* **Conjecture 1** (`UnionJack`; note eq. (2.1)): `g_T = (-1)^N [TC_T]` at `ε₁ = α`, `ε₂ = -1`, for
  every triple. **Proved** as `unionJack` (`UnionJackTheorem.lean`), from Theorem A.2 of the note
  (Statement F, published without proof, whose form in the classes `[𝔑_μ]` is ours:
  `costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds`) and
  `nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi_holds`, both left as `sorry` (see
  their docstrings). `nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi` combines Nakajima's published theorem on the fixed points
  (arXiv:1401.6782v1, Thm. 3.18 and Cor. 3.20) with our identification of Nakajima's isomorphism
  with the map `Ψ` (Theorem A.6 of the note, with its Proposition A.5). The proof also uses
  `[V_T] ≠ 0` (`tangentSpaceNonzero`, `TangentSpaceProof.lean`) and the Jack norm formula
  (`jackForm_jackJ_self`, `JackLimitMain.lean`), both proved.
* **Conjecture 2** (`UnionMac`; Claim K, note eq. (2.2)): for every triple with `I_T ∈ 𝔏`,
  `G_T = (-1)^N ∏_{b∈μ} q^{arm b} ∏_{b∈ν} q^{arm b} ∏_{b∈λ} t^{leg b + 1} · 𝒦(TC_T)` at `u = q`,
  `v = 1/t`. `unionMac` in `UnionFKTheorem.lean` proves this from Statement F_K via
  Proposition C.2 of the note. `unionMacAll` gives the same identity at every size-matched triple.
* **Claim D** (`UnionDim`; note §10): for every line `ℓ` the triples of `𝔏_{r,s}` whose three
  subschemes are supported on `ℓ` form a set of dimension at most `r + s`. A subscheme with ideal
  `I` is supported on `ℓ = {a x + b y + c = 0}` exactly when `a x + b y + c` is nilpotent on
  `ℂ[x, y]/I`, that is when `(a X + b Y + c)^k = 0` for the multiplication matrices of size `k`.
  The charts at the triples of partitions cover `H_r × H_s × H_{r+s}`, so Claim D is the bound in
  every chart. **Reported false for `r, s ≥ 6`**: the triples of `𝔏_{6,6}` supported at the
  origin form a set of dimension at least `12`, from the family `(f, g_1 (g_2 + t))`
  (`union_correspondence_note.tex` §10, the proposition labelled `prop:Dfails`). The note records
  a referee pass on §10 through this proposition, with the verdict "correct after the listed
  repairs", which confirmed the dimension `12` by an exact computation of its own, and a check of
  the proposition by hand.
  See `PunctualLowerBound66` and `ClaimDFalse` in `UnionRoute.lean`.
* **Checks of the conventions** (`Check11`, `Check12`; note Examples 2.5, 2.6, computed by hand):
  for `((1), (1); (2))`, `[TC_T] = 2 ε₁² ε₂²` and `𝒦(TC_T) = (1 - u)(1 - u²)(1 - v)²` in `V_T`;
  for `((1), (2); (3))`, `[TC_T] = 6 ε₁³ ε₂² (ε₂ - ε₁)` and
  `𝒦(TC_T) = (1 - u)(1 - u²)(1 - u³)(1 - v)²(1 - v/u)`. They are stated, not proved, and fix
  the sign conventions of the weights.

`union_jack_and_union_dim_implies_stanley1989_conj_8_3_nonnegativity` records the implication of
union note §10: Conjecture 1 and Claim D imply Stanley's Conjecture 8.3. It is not proved here.
Since Claim D is reported false, this implication does not give Stanley's conjecture;
`UnionRoute.lean` states what the route gives.

The numbers of the union note are those of its merged version of 7 December 2026.
-/

open MvPolynomial SymFun

namespace UnionCorr

noncomputable section

/-! ## Conjectures 1 and 2 -/

/-- **Conjecture 1** (union note eq. (2.1)). For each size-matched triple, the integral Jack
pairing is `(-1)^|λ|` times the multidegree of the tangent cone in `V_T` at `ε₁ = α`, `ε₂ = -1`.
The chart-space equality below includes the multidegree of `V_T` as a factor. -/
def UnionJack : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
      evalJack (classTC μ ν lam) =
        (-1) ^ lam.size * jackPair jackAlpha P μ ν lam * evalJack (classTS μ ν lam)

/-- **Conjecture 2** (Claim K, union note eq. (2.2)). For every triple `T = (μ, ν; λ)` with
`I_T ∈ 𝔏`, `G_T = (-1)^N · ∏_{b∈μ} q^{arm b} ∏_{b∈ν} q^{arm b} ∏_{b∈λ} t^{leg b + 1} · 𝒦(TC_T)` at
`u = q`, `v = 1/t`, stated in the chart space: `𝒦(TC_T)` there is the `K`-polynomial in `V_T`
times `𝒦(V_T)`. -/
def UnionMac : Prop :=
  ∀ Q : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT Q →
    ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → OnUnion μ ν lam →
      macPair macQ macT Q μ ν lam * kEval macQ macT⁻¹ (kTS μ ν lam) =
        (-1) ^ lam.size * macMono macQ macT μ ν lam * kEval macQ macT⁻¹ (kTC μ ν lam)

/-! ## Claim D -/

/-- The generic matrix `a X + b Y + c` of the factor `μ` with coordinates `ι`. -/
def lineMat {σ : Type*} (μ : YoungDiagram) (ι : ChartVar μ → σ) (a b c : ℂ) :
    Matrix (Cell μ) (Cell μ) (MvPolynomial σ ℂ) :=
  a • mulMat μ (fun v => X (ι v)) .x + b • mulMat μ (fun v => X (ι v)) .y + c • 1

/-- The ideal of the points of the chart space at which `(a X + b Y + c)^k = 0`, for the factor
`μ` of size `k` with coordinates `ι`. -/
def nilIdeal {σ : Type*} (μ : YoungDiagram) (ι : ChartVar μ → σ) (a b c : ℂ) :
    Ideal (MvPolynomial σ ℂ) :=
  Ideal.span (Set.range fun p : Cell μ × Cell μ => (lineMat μ ι a b c ^ μ.size) p.1 p.2)

/-- The ideal of the points of the chart space of a triple at which the three subschemes are
supported on the line `a x + b y + c = 0`. -/
def lineIdeal (μ ν lam : YoungDiagram) (a b c : ℂ) : Ideal (MvPolynomial (TVar μ ν lam) ℂ) :=
  nilIdeal μ Sum.inl a b c ⊔ nilIdeal ν (Sum.inr ∘ Sum.inl) a b c ⊔
    nilIdeal lam (Sum.inr ∘ Sum.inr) a b c

/-- **Claim D** (union note §10). For every line `a x + b y + c = 0` and every chart of
`H_r × H_s × H_{r+s}`, the points of `𝔏_{r,s}` whose three subschemes are supported on the line
form a set of dimension at most `r + s`. Reported false for `r, s ≥ 6` (`ClaimDFalse`). -/
def UnionDim : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
    ∀ a b c : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      Geo.krullDim (unionIdeal μ ν lam ⊔ lineIdeal μ ν lam a b c) ≤
        ((μ.size + ν.size : ℕ) : WithBot ℕ∞)

/-- **Union note §10.** Conjecture 1 and Claim D imply Stanley's Conjecture 8.3. Not proved here.
Claim D is reported false for `r, s ≥ 6`, so this does not give Stanley's conjecture. -/
def union_jack_and_union_dim_implies_stanley1989_conj_8_3_nonnegativity : Prop :=
  UnionJack → UnionDim → stanley1989_conj_8_3_nonnegativity

/-! ## Checks of the conventions (union note, Examples 2.5 and 2.6) -/

/-- The partition `(1)`. -/
def row1 : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)

/-- The partition `(2)`. -/
def row2 : YoungDiagram := YoungDiagram.ofRowLens [2] (by decide)

/-- The partition `(3)`. -/
def row3 : YoungDiagram := YoungDiagram.ofRowLens [3] (by decide)

/-- **Example 2.5**, `T = ((1), (1); (2))`: `I_T ∈ 𝔏`, `[TC_T] = 2 ε₁² ε₂²` and
`𝒦(TC_T) = (1 - u)(1 - u²)(1 - v)²` in `V_T`. Here the `K`-polynomials are evaluated at
`e^{ε₁} = u`, `e^{ε₂} = v` with `u = macQ`, `v = macT` used as two independent variables, not at
`v = 1/t` as in Claim K. The same holds in `Check12`. -/
def Check11 : Prop :=
  OnUnion row1 row1 row2 ∧
    projT (classTC row1 row1 row2) = 2 * X 0 ^ 2 * X 1 ^ 2 * projT (classTS row1 row1 row2) ∧
    kEval macQ macT (kTC row1 row1 row2) =
      (1 - macQ) * (1 - macQ ^ 2) * (1 - macT) ^ 2 * kEval macQ macT (kTS row1 row1 row2)

/-- **Example 2.6**, `T = ((1), (2); (3))`: `I_T ∈ 𝔏`, `[TC_T] = 6 ε₁³ ε₂² (ε₂ - ε₁)` and
`𝒦(TC_T) = (1 - u)(1 - u²)(1 - u³)(1 - v)²(1 - v/u)` in `V_T`. -/
def Check12 : Prop :=
  OnUnion row1 row2 row3 ∧
    projT (classTC row1 row2 row3) =
      6 * X 0 ^ 3 * X 1 ^ 2 * (X 1 - X 0) * projT (classTS row1 row2 row3) ∧
    kEval macQ macT (kTC row1 row2 row3) =
      (1 - macQ) * (1 - macQ ^ 2) * (1 - macQ ^ 3) * (1 - macT) ^ 2 * (1 - macT / macQ) *
        kEval macQ macT (kTS row1 row2 row3)

end

end UnionCorr
