import StanleyConj.MacdonaldFlowKernelClearing
import StanleyConj.MacdonaldFlowShiftCone

/-!
# The Macdonald coefficient, the signed lattice sum and the tangent cone

This module proves the signed edge and block formula for every Macdonald coefficient and
combines it with Claim K and the ambient identity. The three identities compared are
equations (1), (3) and (4) of `notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`,
§1.

**Notation.** Fix a triple T = (μ, ν; λ) and a family P of symmetric functions over
QQt = ℚ(q, t). A Macdonald family is a family P with `SymFun.IsMacdonaldP macQ macT P`, and
its integral forms are J_ρ := c_ρ P_ρ. The Macdonald coefficient is
G_T := ⟨J_μ J_ν, J_λ⟩_{q,t}. Put s := μ′₂, the length of the second column of μ, and
R := |μ| − ℓ(μ), the number of cells of μ outside its first column. Let n be the number of
columns of λ in which λ has more cells than ν. For a partition ρ, a(ρ) is the sum of the arm
lengths of its cells and b(ρ) is the sum of their leg lengths plus |ρ|.

* 𝒩ₛ(T) (`MacdonaldFlow.clearedNumerator`) is the cleared numerator, equation (2) of the
  note: the sum, over the integral forward vectors f of the flow polytope 𝒫_{n,R,s}, of the
  signed edge and block weight W_μ(f) times the monomial Z^r X^c of the margins (r, c) of f at
  the physical nodes. Each forward vector counts once, whatever the number of its return
  tables.
* The shift numerator N^shift_s(T) (`MacdonaldFlow.shiftNumerator`) is the sum, over the words κ
  of the first-column expansion of μ, of the input coefficient of κ times the shift sum of κ
  applied to the cleared product for capacity s, at the source nodes and starting at the zero
  shift vector. It applies the difference operators of the words instead of summing over the
  integral points.
* Eₛ (`MacdonaldFlow.endpointFactor`) is the endpoint factor (B/A) C_{h,s}, the product of the
  reversed hook ratio B/A and the correction C_{h,s}.
* The flow pairing (`MacdonaldFlow.flowPairing`) is Eₛ · 𝒩ₛ(T) when μ is nonempty,
  |μ| + |ν| = |λ| and ν ⊆ λ. It is the norm j_λ = ⟨J_λ, J_λ⟩ when μ is empty and ν = λ, and 0
  otherwise.
* D_T (`UnionCorr.macClaimKFactor`) is the signed monomial (−1)^{|λ|} q^{a(μ)+a(ν)} t^{b(λ)},
  and K_{V_T}(TC_T) (`UnionCorr.corrRestrK`) is the K-polynomial of the tangent cone TC_T of
  the union correspondence at the monomial triple, relative to the tangent space V_T of the
  product of Hilbert schemes there, evaluated at (q, t⁻¹). Claim K is equation (1),
  G_T = D_T · K_{V_T}(TC_T).
* For a presentation A of TC_T in the representation 𝒱ₛ of the note
  (`MacdonaldFlow.Cone.Presentation`), K_{𝒱ₛ}(TC_T) is `A.coneK`, and m_μ
  (`MacdonaldFlow.coneMonomial`) is q^{a(μ)} t^{k(k+1)/2} with k = |μ|. The ambient identity is
  equation (4), 𝒩ₛ(T) = m_μ · K_{𝒱ₛ}(TC_T).
* Excess overlap at s (`MacdonaldFlow.ExcessOverlap`) is the condition ν′_b + s < λ′_{b+1} for
  some column b. By `MacdonaldFlow.endpointFactor_eq_zero_iff` it is equivalent to Eₛ = 0.

**Main results.** These are all the declarations of the module.

* `MacdonaldFlow.clearedNumerator_eq_shiftNumerator`: 𝒩ₛ(T) = N^shift_s(T) for every family P,
  Macdonald or not, and all diagrams μ, ν, λ.
* `MacdonaldFlow.fittingClearedWords`: the hypothesis `MacdonaldFlow.FittingClearedWords` of
  the strip reduction holds for every family P and all μ, ν, λ.
* `MacdonaldFlow.macPair_eq_flowPairing`: for every Macdonald family P and all μ, ν, λ, G_T
  equals the flow pairing.
* `MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum`: equation (3), G_T = Eₛ · 𝒩ₛ(T), for a
  Macdonald family P, μ nonempty, |μ| + |ν| = |λ| and ν ⊆ λ, whatever the
  Littlewood–Richardson coefficient.
* `MacdonaldFlow.corrRestrK_eq_flowPairing_div`: for every Macdonald family P and all μ, ν, λ,
  K_{V_T}(TC_T) is the flow pairing divided by D_T.
* `MacdonaldFlow.clearedNumerator_eq_corrRestrK_ratio`: 𝒩ₛ(T) = D_T · K_{V_T}(TC_T) / Eₛ for a
  Macdonald family P, μ nonempty, |μ| + |ν| = |λ|, ν ⊆ λ and no excess overlap at s.
* `MacdonaldFlow.Cone.Presentation.threeEqualities_of_not_excessOverlap`: (1), (3) and (4) hold
  for a given presentation A and a Macdonald family P when μ is nonempty, |μ| + |ν| = |λ|,
  ν ⊆ λ and there is no excess overlap at s.
* `MacdonaldFlow.Cone.Presentation.threeEqualities_holds`: (1), (3) and (4) hold for a given
  presentation A and a Macdonald family P when μ is nonempty and the triple has Schur support.
* `MacdonaldFlow.Cone.ambientSpaceTheorem_iff_nonempty_presentation`: the ambient theorem
  `MacdonaldFlow.Cone.AmbientSpaceTheorem` is equivalent to the existence of a presentation for
  every triple with nonempty inputs and Schur support.

**Proof status.** The first four results have no admitted inputs and do not use Claim K. The
others use Claim K through `MacdonaldFlow.macPair_eq_claimKFactor_mul_corrRestrK`. Lean proves
Claim K from two cited theorems of Haiman, *Hilbert schemes, polygraphs and the Macdonald
positivity conjecture*, J. Amer. Math. Soc. 14 (2001), 941–1006, Theorems 1 and 2
(`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`UnionCorr.haiman2001_theorem_2_monomial_fibre`). These are their only admitted inputs.

**Sources.** Equations (1)–(4) of `notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`,
§1. The sections "From edges to shifts" and "When can we divide by the endpoint factor?" of
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md` describe the Lean proofs.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun Geo

namespace MacdonaldFlow

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- For every family P and all partitions μ, ν, λ, the cleared numerator 𝒩ₛ(T) at the physical
nodes equals the shift numerator N^shift_s(T) with the same input coefficients. The proof
interchanges the sums over forward vectors and words and applies
`MacdonaldFlow.clearedWordIdentity` to each word. No condition on P, containment, sizes or Schur
support is needed. The identity compares the numerators themselves. Under excess overlap Eₛ = 0, so
an equality of the pairings Eₛ · 𝒩ₛ(T) would not imply it. -/
theorem clearedNumerator_eq_shiftNumerator (P : YoungDiagram → SymFun QQt)
    (μ ν lam : YoungDiagram) :
    clearedNumerator P μ ν lam = shiftNumerator P μ ν lam := by
  unfold clearedNumerator latticeSum physicalSummand signedWeight shiftNumerator
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun κ hκ => ?_
  have he := clearedWordIdentity ν lam (mem_words.mp hκ).1 (mem_words.mp hκ).2
  rw [← show wordSum _ _ _ _ _ = _ from he, wordSum, latticeSum, mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- The hypothesis `MacdonaldFlow.FittingClearedWords P μ ν λ` of the strip reduction holds for
all P, μ, ν and λ. Every word κ with |κ| ≤ R and at most s rows satisfies the cleared word
identity (`MacdonaldFlow.ClearedWordIdentity`) by `MacdonaldFlow.clearedWordIdentity`, without
the restrictions on row lengths and input coefficients that the hypothesis allows. -/
theorem fittingClearedWords (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) :
    FittingClearedWords P μ ν lam := by
  intro _ _ _ _ κ hκ _ _ _
  exact clearedWordIdentity ν lam (mem_words.mp hκ).1 (mem_words.mp hκ).2

/-- The signed edge and block formula for every Macdonald coefficient. If P is a Macdonald
family, then for all partitions μ, ν, λ, G_T = ⟨J_μ J_ν, J_λ⟩_{q,t} equals the flow pairing
(`MacdonaldFlow.flowPairing`). For μ nonempty, ν ⊆ λ and |μ| + |ν| = |λ| this is Eₛ · 𝒩ₛ(T)
with s = μ′₂, a sum in which each integral forward vector of the flow polytope contributes
once. For μ empty it is the norm j_λ if ν = λ and 0 otherwise, and in the remaining cases it
is 0.

The proof combines the first-column expansion of J_μ with the strip and clearing identities,
through `MacdonaldFlow.macPair_eq_flowPairing_of_clearedWords` and `fittingClearedWords`. It
uses neither Claim K nor a presentation of the cone. -/
theorem macPair_eq_flowPairing (hP : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) :
    macPair macQ macT P μ ν lam = flowPairing P μ ν lam :=
  macPair_eq_flowPairing_of_clearedWords hP (fittingClearedWords P μ ν lam)

/-- Equation (3) of `notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1. If P is a
Macdonald family, μ is nonempty, |μ| + |ν| = |λ| and ν ⊆ λ, then G_T = Eₛ · 𝒩ₛ(T), where
s = μ′₂, Eₛ = (B/A) C_{h,s} is the endpoint factor and 𝒩ₛ(T) is the signed edge and block sum
at the physical nodes. The identity holds for every Littlewood–Richardson coefficient,
including zero. Under excess overlap Eₛ vanishes and both sides are zero. The proof does not
divide by Eₛ: it applies `MacdonaldFlow.clearedNumerator_eq_shiftNumerator` and
`MacdonaldFlow.macPair_eq_endpointFactor_mul_shiftNumerator`. -/
theorem macPair_eq_endpointFactor_mul_latticeSum (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam) :
    macPair macQ macT P μ ν lam =
      endpointFactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam := by
  rw [clearedNumerator_eq_shiftNumerator,
    macPair_eq_endpointFactor_mul_shiftNumerator hP hm hs hn]

/-- For every Macdonald family P and all partitions μ, ν, λ, K_{V_T}(TC_T) is the flow pairing
divided by D_T, the signed monomial of Claim K. D_T is nonzero for every triple. When
|μ| + |ν| ≠ |λ|, both K_{V_T}(TC_T) and the Macdonald coefficient are zero. The proof combines
`MacdonaldFlow.macPair_eq_flowPairing` with equation (1) and so uses Claim K. -/
theorem corrRestrK_eq_flowPairing_div (hP : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) :
    corrRestrK μ ν lam = flowPairing P μ ν lam / macClaimKFactor μ ν lam := by
  rw [eq_div_iff (macClaimKFactor_ne_zero _ _ _),mul_comm,
    ← macPair_eq_flowPairing hP,macPair_eq_claimKFactor_mul_corrRestrK hP]

/-- Let P be a Macdonald family, let μ be nonempty, let ν ⊆ λ with |μ| + |ν| = |λ|, and assume
there is no excess overlap at s = μ′₂. Then 𝒩ₛ(T) = D_T · K_{V_T}(TC_T) / Eₛ. The absence of
excess overlap is equivalent to Eₛ ≠ 0, which permits the division. The Macdonald coefficient G_T may be
zero, and Schur support is not assumed. The proof combines equations (1) and (3) and so uses
Claim K. -/
theorem clearedNumerator_eq_corrRestrK_ratio (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam)
    (ho : ¬ ExcessOverlap ν lam (μ.colLen 1)) :
    clearedNumerator P μ ν lam =
      macClaimKFactor μ ν lam * corrRestrK μ ν lam / endpointFactor ν lam (μ.colLen 1) := by
  rw [eq_div_iff (mt endpointFactor_eq_zero_iff.mp ho),mul_comm,
    ← macPair_eq_endpointFactor_mul_latticeSum hP hm hs hn,macPair_eq_claimKFactor_mul_corrRestrK hP]

namespace Cone

/-- Let A be a presentation of TC_T in 𝒱ₛ, let P be a Macdonald family, let μ be nonempty, let
ν ⊆ λ with |μ| + |ν| = |λ|, and assume there is no excess overlap at s = μ′₂. Then (1), (3)
and (4) hold for A and P (`MacdonaldFlow.Cone.ThreeEqualities`). The weights of A give the
endpoint identity (8) of the note by
`MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity_of_not_excessOverlap`, which reduces
(4) to (3). Schur support is not assumed. The proof uses Claim K for (1). -/
theorem Presentation.threeEqualities_of_not_excessOverlap (A : Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size)
    (hn : ν ≤ lam) (ho : ¬ ExcessOverlap ν lam (μ.colLen 1)) : ThreeEqualities A P := by
  have he := A.ambient.endpointIdentity_of_not_excessOverlap hn hs ho
  have hp := macPair_eq_endpointFactor_mul_latticeSum hP hm hs hn
  exact ⟨macPair_eq_claimKFactor_mul_corrRestrK hP _ _ _,hp,
    (he.ambientIdentity_iff A hP hs).mpr hp⟩

/-- Let A be a presentation of TC_T in 𝒱ₛ, let P be a Macdonald family, let μ be nonempty, and let
the triple have Schur support (a positive Littlewood–Richardson coefficient). Then (1), (3)
and (4) hold for A and P. Schur support gives |μ| + |ν| = |λ|, ν ⊆ λ and, for nonempty μ, the
absence of excess overlap, so
`MacdonaldFlow.Cone.Presentation.threeEqualities_of_not_excessOverlap` applies. When both
inputs are nonempty, `MacdonaldFlow.Cone.threeEqualities_exists` supplies a presentation. This
form keeps a presentation already chosen by the caller. The proof uses Claim K. -/
theorem Presentation.threeEqualities_holds (A : Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (h : SchurSupported μ ν lam) :
    ThreeEqualities A P :=
  A.threeEqualities_of_not_excessOverlap hP hm h.size h.diagrams_le.2 (h.not_excessOverlap hm)

/-- The ambient theorem `MacdonaldFlow.Cone.AmbientSpaceTheorem` holds if and only if every triple
with nonempty inputs and Schur support has a presentation of TC_T in 𝒱ₛ. One direction
forgets the identity (4). For the other, `MacdonaldFlow.Cone.ambientSpaceTheorem_iff` reduces
(4) in each presentation to equation (3), which
`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum` proves. That reduction uses Claim K.
`MacdonaldFlow.Cone.nonempty_presentation` proves the condition on presentations, and
`MacdonaldFlow.Cone.ambientSpaceTheorem_holds` the theorem. -/
theorem ambientSpaceTheorem_iff_nonempty_presentation :
    AmbientSpaceTheorem ↔ ∀ μ ν lam : YoungDiagram, 0 < μ.size → 0 < ν.size →
      SchurSupported μ ν lam → Nonempty (Presentation μ ν lam) := by
  rw [ambientSpaceTheorem_iff]
  exact ⟨fun h μ ν lam hm hn hs => (h μ ν lam hm hn hs).1, fun h μ ν lam hm hn hs =>
    ⟨h μ ν lam hm hn hs,fun _ hP =>
      macPair_eq_endpointFactor_mul_latticeSum hP hm hs.size hs.diagrams_le.2⟩⟩

end Cone
end MacdonaldFlow
