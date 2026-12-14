import StanleyConj.MacdonaldFlowLatticeFormula
import StanleyConj.MacdonaldPhysicalWalls

/-!
# Wall factorization of the signed lattice sum and of the Macdonald pairing

This module transfers the wall factorization of the operator numerator
(`MacdonaldFlow.Wall.numerator_factorization`) to the signed lattice sum over the flow
polytope, to the cleared numerator 𝒩ₛ(T) of a triple, to the integral Macdonald pairing and
to the cone class of Claim K.

**Notation.** Work in QQt = ℚ(q, t) with u := t⁻¹ and β := q/t. The flow polytope 𝒫_{n,R,s}
has n sources, n sinks, R intermediate positions and capacity s, and
`MacdonaldFlow.flows n R s` is the finite set of its integral forward vectors f. For a word κ,
the word weight ω_κ(f) (`MacdonaldFlow.wordWeight κ f`) is zero if any position
after the first |κ| has positive throughput. Otherwise it is the product of the edge
and block weights. The margins of f (`MacdonaldFlow.margins f`) are the sink inflows rᵢ(f)
and the source outflows dⱼ(f), and the margin monomial of f is
M(f) := ∏ Zᵢ^{rᵢ(f)} ∏ Xⱼ^{dⱼ(f)} (`MacdonaldFlow.marginMonomial X Z (margins f)`). For a
coefficient function c on partitions, the signed lattice sum is

  L(c) := ∑_{f ∈ flows n R s} (∑_{κ ∈ words R s} c(κ) ω_κ(f)) M(f).

The source nodes X are regular (`MacdonaldFlow.Kernel.Regular`) if for every shift vector a
the shifted nodes u^{a_l} X_l are nonzero and pairwise distinct.

For a triple T = (μ, ν; λ), take s := μ'₂, the length of the second column of μ, and
R := |μ| − ℓ(μ). With the physical nodes of `MacdonaldPhysicalWalls` and the input
coefficients c_μ (`MacdonaldFlow.inputCoeff P μ`), the signed lattice sum is the cleared
numerator 𝒩ₛ(T) (`MacdonaldFlow.clearedNumerator P μ ν λ`). The endpoint factor is Eₛ
(`MacdonaldFlow.endpointFactor ν λ s`), and G_T := ⟨J_μ J_ν, J_λ⟩_{q,t} is the integral
Macdonald pairing. Walls, the double star, the window product W and the residual N'(c) are
those of `MacdonaldFlowWalls`.

The triple has Schur support (`MacdonaldFlow.SchurSupported`) if the Littlewood–Richardson
coefficient c^λ_{μν} is positive. TC_T is the tangent cone of the union correspondence at the
monomial triple. A presentation A of TC_T in the second ambient representation 𝒱ₛ of
`MacdonaldFlowThreeEqualities` (`MacdonaldFlow.Cone.Presentation`) gives its K-polynomial
K_{𝒱ₛ}(TC_T) (`A.coneK`). The cone monomial is m_μ := q^{a(μ)} t^{k(k+1)/2}
(`MacdonaldFlow.coneMonomial μ`), where k = |μ| and a(μ) is the sum of the arm lengths of the
cells of μ. Claim K is the identity G_T = D_T · K_{V_T}(TC_T) of equation (1) in
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1, where V_T is the tangent space
of the product of Hilbert schemes at the monomial triple and D_T a signed monomial.

**Main results.**

* `MacdonaldFlow.Wall.latticeSum_factorization`: for regular X, arbitrary Z, p < s and a pivot
  on a wall of level p, L(c) = W · N'(c).
* `MacdonaldFlow.Wall.clearedNumerator_factorization`: at the physical nodes and on either
  wall of level p < μ'₂, 𝒩ₛ(T) = W · N'(c_μ). It holds for every family P and every triple.
* `MacdonaldFlow.Wall.clearedNumerator_div_windowProduct`: at the physical nodes, 𝒩ₛ(T)
  divided by the window product equals the residual.
* `MacdonaldFlow.Wall.macPair_factorization_of_nested`: for a Macdonald family, a nonempty μ,
  ν ⊆ λ and |μ| + |ν| = |λ|, G_T = Eₛ · W · N'(c_μ). It holds when the LR coefficient is zero
  and when Eₛ vanishes.
* `MacdonaldFlow.Wall.coneK_factorization`: for a Macdonald family, on Schur support with μ
  nonempty, m_μ · K_{𝒱ₛ}(TC_T) = W · N'(c_μ) for every presentation of the tangent cone TC_T.
  This uses Claim K.

**Proof status.** The first four results are proved in Lean with no admitted inputs. The
cone factorization uses Claim K through `MacdonaldFlow.Cone.Presentation.threeEqualities_holds`.
Lean proves Claim K from two cited theorems of Haiman, *Hilbert schemes, polygraphs and the
Macdonald positivity conjecture*, J. Amer. Math. Soc. 14 (2001), Theorems 1 and 2, stated as
`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`UnionCorr.haiman2001_theorem_2_monomial_fibre`. These are the only admitted inputs of the
cone factorization.

**Sources.** Theorem 5 and (14) in §4 of the note *Wall factorization on a single route
triangulation*, `bdd_route_walls.md`, on the unpushed branch `codex/bdd-circular-lattice`
(commit `b0e09dd`). On this branch the last paragraph of the section "From edges to shifts" in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md` describes these results, and
equation (4) of `notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1, is the
identity 𝒩ₛ(T) = m_μ · K_{𝒱ₛ}(TC_T) used for the cone factorization.
-/

noncomputable section

open Finset SymFun UnionCorr UnionCorr.Windowing

namespace MacdonaldFlow.Wall

variable {n R s p : ℕ} {side : Side} {P : YoungDiagram → SymFun QQt}
    {μ ν lam : YoungDiagram}

/-- Wall factorization of the signed lattice sum. Let X be a regular list of source nodes and Z an
arbitrary list of sink nodes, let p < s, and let the pivot (i, j) lie on the upper wall
u^p Zᵢ Xⱼ = 1 or the lower wall u^p Zᵢ Xⱼ = β. Then for every R and every coefficient function
c, the signed lattice sum L(c) over the integral points of 𝒫_{n,R,s} with word coefficients c
equals W · N'(c), the window product times the residual. The window product runs over the
boxes of lattice row i and lattice column j, with the pivot counted once.

Regularity of X lets `MacdonaldFlow.Kernel.lattice_word` identify the lattice sum of each word
with its cleared shift evaluation. After the sums over flows and words are interchanged,
`numerator_factorization` applies. -/
theorem latticeSum_factorization {X Z : Fin n → QQt} (hx : Kernel.Regular X)
    {i j : Fin n} (hp : p < s) (hw : u ^ p * (Z i * X j) = target side)
    (R : ℕ) (c : YoungDiagram → QQt) :
    (latticeSum fun f : Flow n R s =>
      (∑ κ ∈ words R s, c κ * wordWeight κ f) * marginMonomial X Z (margins f)) =
      windowProduct side s p X Z i j * residual side R s p c X Z i j := by
  rw [← numerator_factorization hp hw,numerator,latticeSum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun κ hκ => ?_
  have he := Kernel.lattice_word hx Z (mem_words.mp hκ).1 (mem_words.mp hκ).2
  unfold terminal
  rw [← he,latticeSum,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

variable {i j : Fin (growingColumns ν lam)}

/-- Wall factorization of 𝒩ₛ(T). Let p < μ'₂ and let the box (i, j) of growing columns lie on the
upper or the lower wall of level p at the physical nodes. Then 𝒩ₛ(T) = W · N'(c_μ), the window
product times the residual with the input coefficients of μ. The physical source nodes are regular
for all diagrams by `MacdonaldFlow.Kernel.regular_Xnode`. The statement holds for every family P and
every triple, with no Macdonald axioms and no condition on sizes or containment. -/
theorem clearedNumerator_factorization (P : YoungDiagram → SymFun QQt)
    (hp : p < μ.colLen 1)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side) :
    clearedNumerator P μ ν lam =
      windowProduct side (μ.colLen 1) p (Xnode ν lam) (Znode ν lam) i j *
        residual side (μ.size - μ.length) (μ.colLen 1) p (inputCoeff P μ)
          (Xnode ν lam) (Znode ν lam) i j :=
  latticeSum_factorization (Kernel.regular_Xnode ν lam) hp hw _ _

/-- Under the hypotheses of `clearedNumerator_factorization`, 𝒩ₛ(T) divided by the window product
equals the residual. Only the window product is cancelled, and it is nonzero by
`physical_window_ne`. The identity holds also when Eₛ or G_T vanishes. -/
theorem clearedNumerator_div_windowProduct (P : YoungDiagram → SymFun QQt)
    (hp : p < μ.colLen 1)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side) :
    clearedNumerator P μ ν lam /
      windowProduct side (μ.colLen 1) p (Xnode ν lam) (Znode ν lam) i j =
        residual side (μ.size - μ.length) (μ.colLen 1) p (inputCoeff P μ)
          (Xnode ν lam) (Znode ν lam) i j := by
  rw [clearedNumerator_factorization P hp hw,mul_div_cancel_left₀ _ (physical_window_ne hw _)]

/-- Wall factorization of the integral Macdonald pairing. Let P be a Macdonald family, let μ be
nonempty, let ν ⊆ λ with |μ| + |ν| = |λ|, let p < s = μ'₂, and let the box (i, j) lie on the
upper or the lower wall of level p at the physical nodes. Then G_T = Eₛ · W · N'(c_μ), the
endpoint factor times the window product times the residual. The proof rewrites
G_T = Eₛ · 𝒩ₛ(T) by `MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum` and factors
𝒩ₛ(T). It does not divide by Eₛ and applies when the LR coefficient is zero. -/
theorem macPair_factorization_of_nested (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam)
    (hp : p < μ.colLen 1)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side) :
    macPair macQ macT P μ ν lam =
      endpointFactor ν lam (μ.colLen 1) *
        (windowProduct side (μ.colLen 1) p (Xnode ν lam) (Znode ν lam) i j *
          residual side (μ.size - μ.length) (μ.colLen 1) p (inputCoeff P μ)
            (Xnode ν lam) (Znode ν lam) i j) := by
  rw [macPair_eq_endpointFactor_mul_latticeSum hP hm hs hn,clearedNumerator_factorization P hp hw]

/-- Wall factorization of the cone class. Let A be a presentation of the tangent cone TC_T in 𝒱ₛ,
let P be a Macdonald family, let μ be nonempty, let the triple have Schur support, let p < s = μ'₂,
and let the box (i, j) lie on a wall of level p at the physical nodes. Then
m_μ · K_{𝒱ₛ}(TC_T) = W · N'(c_μ), where m_μ := q^{a(μ)} t^{k(k+1)/2} with k = |μ|
(`MacdonaldFlow.coneMonomial μ`) and
K_{𝒱ₛ}(TC_T) is the K-polynomial of A (`A.coneK`). The proof substitutes equation (4), the field
`flow_cone` of the conclusion of `MacdonaldFlow.Cone.Presentation.threeEqualities_holds`, into
`clearedNumerator_factorization`. It depends on Claim K. When both inputs are nonempty,
`MacdonaldFlow.Cone.nonempty_presentation` supplies a presentation A. -/
theorem coneK_factorization (A : Cone.Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (h : SchurSupported μ ν lam)
    (hp : p < μ.colLen 1)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side) :
    coneMonomial μ * A.coneK =
      windowProduct side (μ.colLen 1) p (Xnode ν lam) (Znode ν lam) i j *
        residual side (μ.size - μ.length) (μ.colLen 1) p (inputCoeff P μ)
          (Xnode ν lam) (Znode ν lam) i j :=
  Eq.trans (Eq.symm (show clearedNumerator P μ ν lam = _ from
    (A.threeEqualities_holds hP hm h).flow_cone)) (clearedNumerator_factorization P hp hw)

end MacdonaldFlow.Wall
