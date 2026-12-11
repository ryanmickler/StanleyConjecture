import StanleyConj.WindowCor
import StanleyConj.MWFormula

/-!
# The `K`-theoretic form of Statement F

This file states the `K`-theoretic form of Statement F, that the product induced by the class of
the union correspondence in `K`-theory is the product of Macdonald's integral forms, and its two
equivalent forms. The proofs of the equivalences are in `UnionFKProofs.lean`.

**Sources.**
* `union_correspondence_note.tex` (`stanley/hidden_structure_2/`, version of 7–8 December 2026,
  refereed), Appendix C, called the note, ours and unpublished.
* M. Haiman, *Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*, J. Amer. Math.
  Soc. 14 (2001), arXiv:math/0010246v2, for the identification of `K`-theory with symmetric
  functions.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (6.19), (8.7).

**The localized model**, as for Statement F (`UnionGrojnowski.lean`), now in `K`-theory over
`ℚ(q, t)`, with `q = u = e^{ε₁}` and `t = v⁻¹ = e^{-ε₂}`. For a box of `λ` with arm `a` and leg
`l`, and `n(λ') = Σ a` (`armSum`), `n(λ) = Σ l` (`legSum`):
* `E_λ = ∏ (1 - q^{-(a+1)} t^{-l})(1 - q^a t^{l+1})` (`eulerK`): the restriction of the class of
  the skyscraper sheaf of `I_λ`, the alternating sum of the exterior powers of the cotangent space.
* `K^∨_T = 𝒦(TC_T)` at `u = q`, `v = 1/t`, the restriction of the dual of `[𝒪_𝔏]` at `I_T`
  (note (C4)); here `𝒦` in the chart space divided by `𝒦(V_T)` (`corrRestrK`).
* `(a ⋆ b)(λ) = Σ_{μ,ν} (t/q)^N K^∨_{(μ,ν;λ)} a(μ) b(ν) / (E_μ E_ν)` (`corrProdK`, note (C.4)):
  the product induced by `e^{-Nβ} [𝒪_𝔏]^∨` through the localization formula.
* `ι(δ_λ) = n_λ J_λ` with `n_λ = (-1)^{|λ|} q^{-n(λ')} t^{-|λ|}` (`normK`), `δ_λ` the function
  with the value `E_λ` at `λ` (`fixedClassK`), and `J_λ` Macdonald's integral form (`toSymK`).
  Haiman's identification is this map composed with the automorphism `p_k ↦ p_k/(1 - t^{-k})`
  (`haimanPi` in `UnionFKHaiman.lean`, note Lemma C.1).

**Statements.**
* `union_correspondence_k_product_eq_macdonald_j_product`: `ι(a ⋆ b) = ι(a) ι(b)` (note,
  Statement F_K). Proved in `UnionFKTheorem.lean` using the three cited inputs listed there.
* `union_correspondence_k_product_eq_macdonald_j_product_on_fixed_points`:
  the form (ii) of note Prop. C.2, on the classes of the fixed points.
* `UnionMacAll`: the form (iii), Claim K at every triple (`UnionMac` without the hypothesis
  `I_T ∈ 𝔏`). `OffUnionVanish`: `G_T = 0` when `I_T ∉ 𝔏`.
* `TangentSpaceKNonzero`: `𝒦(V_T) ≠ 0` at `u = q`, `v = 1/t`, needed to divide by it.
* `union_correspondence_k_product_eq_macdonald_j_product_iff_on_fixed_points`,
  `union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_at_every_triple`,
  `UnionMacAllIff`: the equivalences of note
  Prop. C.2, given `TangentSpaceKNonzero` and Macdonald's norm formula (`macdonald1995_vi_eq_6_19_norm_formula`,
  `MWFormula.lean`, a hypothesis here, proved as `MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds`). Proved in
  `UnionFKProofs.lean`.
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

/-- `K^∨_T`: `𝒦(TC_T)` in `V_T` at `u = q`, `v = 1/t`, as `𝒦` in the chart space divided by
`𝒦(V_T)`. It is `0` unless `|λ| = |μ| + |ν|`. -/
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

/-- `ι`: the class with restrictions `a` is `Σ_λ a(λ)/E_λ δ_λ`, and `δ_λ ↦ n_λ J_λ`. -/
def toSymK (P : YoungDiagram → SymFun QQt) (a : YoungDiagram → QQt) : SymFun QQt :=
  ∑ᶠ lam, (a lam / eulerK lam * normK lam) • macJ macQ macT P lam

/-! ## Statement F_K and its forms -/

/-- **Statement F_K** (note Appendix C). For any Macdonald family and any two finitely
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
