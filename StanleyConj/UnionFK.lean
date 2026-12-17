import StanleyConj.WindowCor
import StanleyConj.MWFormula

/-!
# Statement F_K in fixed-point coordinates

The input classes are finitely supported functions on Young diagrams with
values in `ℚ(q,t)`. The product `corrProdK` convolves them along the union
correspondence. Statement F_K says that `toSymK` takes this product to
ordinary multiplication of symmetric functions. Its proof is in
`UnionFKTheorem.lean`.

## Normalizations

The manuscript is `stanley/hidden_structure_2/union_correspondence_note.tex`,
Appendix C (commit `a0b4982`, 9 December 2026). Write `N = |λ| = |μ| + |ν|`.

* `fixedClassK λ` is the restriction of the skyscraper sheaf. Its only
  nonzero value is the cotangent Euler factor `eulerK λ` at `λ`.
* `corrRestrK μ ν λ` evaluates the dual class at `(u,v) = (q,t⁻¹)`.
  Equation (C.4) multiplies it by `(t/q)^N` and divides by the two
  input Euler factors when forming `corrProdK`.
* `toSymK` sends `fixedClassK λ` to `normK λ • J_λ`. Composing with
  `haimanPi`, the substitution `p_k ↦ p_k/(1 - t^{-k})`, gives Haiman's
  identification on these classes. See `UnionFKHaiman.lean`, Lemma C.1
  of the note and Haiman, *Hilbert schemes, polygraphs and the Macdonald
  positivity conjecture* (2001), arXiv:math/0010246v2, §3.9, (55)–(56).

## Equivalent formulations

Proposition C.2 passes from arbitrary classes (i) to the coefficients
of `J_μ J_ν` (ii) and then to the Macdonald coefficient at every matching
triple (iii), called `UnionMacAll`. The last form combines `UnionMac`
on the correspondence with `OffUnionVanish` elsewhere. See
`UnionFKProofs.lean` for the equivalences and `FKProofs.coefK` for the
coefficient in (ii). The conversion uses `TangentSpaceKNonzero` and
Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995),
VI (6.19), (8.7), for the norm of the integral form.
-/

open MvPolynomial SymFun

namespace UnionCorr

noncomputable section

/-! ## The localized model in `K`-theory -/

/-- `n(λ') = Σ_{b∈λ} arm(b)`. -/
def armSum (lam : YoungDiagram) : ℕ := ∑ c ∈ lam.cells, lam.arm c

/-- `n(λ) = Σ_{b∈λ} leg(b)`. -/
def legSum (lam : YoungDiagram) : ℕ := ∑ c ∈ lam.cells, lam.leg c

/-- `E_λ = ∏_{b∈λ} (1 - q^{-(a+1)} t^{-l})(1 - q^a t^{l+1})`: the restriction to `I_λ` of the
class of the skyscraper sheaf of `I_λ` (note Appendix C). -/
def eulerK (lam : YoungDiagram) : QQt :=
  ∏ c ∈ lam.cells,
    (1 - (macQ ^ (lam.arm c + 1) * macT ^ lam.leg c)⁻¹) * macLower macQ macT lam c

/-- `n_λ = (-1)^{|λ|} q^{-n(λ')} t^{-|λ|}`, the normalization of Haiman's identification. -/
def normK (lam : YoungDiagram) : QQt :=
  (-1) ^ lam.size * (macQ ^ armSum lam)⁻¹ * (macT ^ lam.size)⁻¹

/-- The dual restriction `K^∨_T` at the monomial triple `T = (μ,ν;λ)`.
At matching sizes divide the K-polynomial of the union tangent cone by
that of the ambient tangent space, both in chart coordinates at `(q,t⁻¹)`.
In other degrees the restriction is zero by definition. -/
def corrRestrK (μ ν lam : YoungDiagram) : QQt :=
  if lam.size = μ.size + ν.size then
    kEval macQ macT⁻¹ (kTC μ ν lam) / kEval macQ macT⁻¹ (kTS μ ν lam)
  else 0

/-- `(a ⋆ b)(λ) = Σ_{μ,ν} (t/q)^N K^∨_{(μ,ν;λ)} a(μ) b(ν) / (E_μ E_ν)` with `N = |λ|`
(note (C.4)). -/
def corrProdK (a b : YoungDiagram → QQt) (lam : YoungDiagram) : QQt :=
  ∑ᶠ (μ : YoungDiagram) (ν : YoungDiagram),
    (macT / macQ) ^ lam.size * corrRestrK μ ν lam * a μ * b ν / (eulerK μ * eulerK ν)

open Classical in
/-- `δ_λ`, the restriction of the class of the skyscraper sheaf of `I_λ`: `E_λ` at `λ`, `0`
elsewhere. -/
def fixedClassK (lam : YoungDiagram) : YoungDiagram → QQt :=
  Pi.single lam (eulerK lam)

/-- The normalized fixed-point map `ι` for the family `P`. For a finitely
supported class `a`, the coefficient of the fixed class at `λ` is
`a(λ)/E_λ`. Multiplying this by `normK λ` gives the coefficient of `J_λ`. -/
def toSymK (P : YoungDiagram → SymFun QQt) (a : YoungDiagram → QQt) : SymFun QQt :=
  ∑ᶠ lam, (a lam / eulerK lam * normK lam) • macJ macQ macT P lam

/-! ## Statement F_K and its forms -/

/-- **Statement F_K** (note Appendix C), the K-theoretic form of Grojnowski's union theorem
(Grojnowski, Math. Res. Lett. 3 (1996), §3, Theorems 2 and 7, stated there in cohomology
without proof). The result is Grojnowski's. For any Macdonald family and any two finitely
supported classes, the normalized fixed-point map sends convolution by the union
correspondence to multiplication of symmetric functions. The proof of Theorem F.2
is `union_correspondence_k_product_eq_macdonald_j_product_holds` in `UnionFKTheorem.lean`. -/
def union_correspondence_k_product_eq_macdonald_j_product : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
    ∀ a b : YoungDiagram → QQt, (Function.support a).Finite → (Function.support b).Finite →
      toSymK P (corrProdK a b) = toSymK P a * toSymK P b

/-- **Form (ii)** (note Prop. C.2):
`J_μ J_ν = Σ_λ q^{n(μ')+n(ν')-n(λ')} (t/q)^N K^∨_{(μ,ν;λ)} / E_λ · J_λ`. -/
def union_correspondence_k_product_eq_macdonald_j_product_on_fixed_points : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
    ∀ μ ν : YoungDiagram,
      macJ macQ macT P μ * macJ macQ macT P ν =
        ∑ᶠ lam, (macQ ^ (armSum μ + armSum ν) / macQ ^ armSum lam * (macT / macQ) ^ lam.size *
          corrRestrK μ ν lam / eulerK lam) • macJ macQ macT P lam

/-- **Form (iii)** (note Prop. C.2): Claim K at every triple,
`G_T 𝒦(V_T) = (-1)^N · q^{n(μ')+n(ν')} t^{n(λ)+N} · 𝒦(TC_T)` at `u = q`, `v = 1/t`, in the chart
space. This is `UnionMac` without the hypothesis `I_T ∈ 𝔏`. -/
def UnionMacAll : Prop :=
  ∀ Q : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT Q →
    ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
      macPair macQ macT Q μ ν lam * kEval macQ macT⁻¹ (kTS μ ν lam) =
        (-1) ^ lam.size * macMono macQ macT μ ν lam * kEval macQ macT⁻¹ (kTC μ ν lam)

/-- `G_T = 0` at the triples with `I_T ∉ 𝔏`. -/
def OffUnionVanish : Prop :=
  ∀ Q : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT Q →
    ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → ¬ OnUnion μ ν lam →
      macPair macQ macT Q μ ν lam = 0

/-- `𝒦(V_T) ≠ 0` at `u = q`, `v = 1/t`, for every triple with `|λ| = |μ| + |ν|`. It follows from
`tangentSpaceKPoly` (proved in `TangentSpaceProof.lean`, with no `sorry`). -/
def TangentSpaceKNonzero : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
    kEval macQ macT⁻¹ (kTS μ ν lam) ≠ 0

/-- Statement F_K and its form on the classes of the fixed points are equivalent (note Prop. C.2,
(i) ⇔ (ii)). -/
def union_correspondence_k_product_eq_macdonald_j_product_iff_on_fixed_points : Prop :=
  union_correspondence_k_product_eq_macdonald_j_product ↔
    union_correspondence_k_product_eq_macdonald_j_product_on_fixed_points

/-- Statement F_K is Claim K at every triple (note Prop. C.2, (i) ⇔ (iii)), given
`TangentSpaceKNonzero` and Macdonald's norm formula. -/
def union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_at_every_triple : Prop :=
  TangentSpaceKNonzero → macdonald1995_vi_eq_6_19_norm_formula →
    (union_correspondence_k_product_eq_macdonald_j_product ↔ UnionMacAll)

/-- Claim K at every triple is `UnionMac` together with `G_T = 0` off `𝔏`, given
`TangentSpaceKNonzero`: off `𝔏` the tangent cone is empty and `𝒦(TC_T) = 0`. -/
def UnionMacAllIff : Prop :=
  TangentSpaceKNonzero → (UnionMacAll ↔ UnionMac ∧ OffUnionVanish)

end

end UnionCorr
