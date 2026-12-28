import StanleyConj.GenStanleyChambers
import StanleyConj.GeoDegeneration
import StanleyConj.TangentSpaceProof
import StanleyConj.UnionJackTheorem

/-!
# Conjectures on the Stanley sums of chambers

This file states conjectures on the Stanley sums of the chambers of a triple: the weight, the
multiplicity modulo 4, the flips away from the attracting diagram, the sums at a box, and the
dimension criterion. They are stated for frame data of the triple. Each conjecture is stated where
no counterexample is known. None is proved, here or in the notes, except at the triples named in
its docstring.

**Sources.** Both are ours and unpublished, in the worktree `blissful-wu-bcf352`, directory
`stanley/hidden_structure_2/`: `chamber_sums_observations_lean_brief.md` (version of 9 December
2026), called the brief, Part 5, and `case2_stanley_sums_note.md` (version of 9 December 2026,
uncommitted), called the note, Section 7 (statements, evidence, the refuted variants, and what the
evidence does not cover). `stanley_sums_note.tex` (`stanley/hidden_structure_2/`, version of
8 December 2026) is cited by its file name.

**The frame of a triple is not in the library.** The note's conjectures are about the cone `K`,
the tangent cone at the fixed point of the triple modulo its vertex space, in a frame of weight
vectors of the maximal torus of the geometric symmetry group, with `f_U` upper and `f_L` lower
fixed hooks on the other boxes. The library has the tangent cone `tangentConeIdeal (unionIdeal μ ν
lam)` in the chart space `TVar μ ν lam` of Haiman's charts, which is larger than the tangent space
`V_T` of the chart and whose coordinates are not paired into boxes. It does not have coordinates
on `V_T` or on `V_T` modulo the vertex space, the pairing of these coordinates into boxes, the
vertex space, or the maximal torus of the geometric symmetry group for a general triple. So the
conjectures are stated for frame data `TripleFrame μ ν lam` (a frame `F` with an ideal `I`, the
numbers `f_U`, `f_L` and a bijection `β` of the boxes of `F` and the fixed boxes with the cells of
the triple) that satisfy the compatibility `TripleFrame.IsCompatible`: every Stanley expansion of a
limit of a generic weight is nonnegative and gives the class of the tangent cone in the form of
Theorem 1.2 (ii) of `stanley_sums_note.tex`, `[TC_T] = [V_T] · Σ_A s(A) Π (U_b + σ) Π (-L_b + σ)`.
For the frames of the note this is Theorem 1.1 of the note (by hand, not formalized). The
compatibility is a condition on classes only, so for frame data other than the note's frames the
statements below with "for every compatible frame" are stronger than the note's conjectures, and
"for some compatible frame" (A1) is weaker; no such other frame data were examined.

**Conjectures** (each a `def … : Prop`, none proved).
* For every triple: (A1) `ConjA1` (a chamber sum of weight 0), (A2) `ConjA2`
  (`m_T ≡ c_T` modulo 4), (A3) `ConjA3` (flips away from the attracting diagram).
* For a triple whose torus separates the boxes (`TripleFrame.HasSeparatingTorus`): (B1) `ConjB1`
  (weight 0 in every chamber), (B2) `ConjB2` (the two sums at a box are 1 and `c_T - 1`), (B3)
  `ConjB3` (the dimension criterion).

**Proved here.** `two_mul_stanleyWeight_modEq` (the identity behind Proposition 5.6 of
`stanley_sums_note.tex`: `2 · weight ≡ Σ_A s(A) - ε σ` modulo 4 for every frame and every `s`),
`conjA2_of_conjA1` (A2 from A1, with the hypotheses `SignedSumIsLR` and `MultiplicityConstant`,
both `def … : Prop` not proved here), and `degeneration_nonneg_of_dim_eq` (the dimension criterion
of B3 with `Geo.degeneration_nonneg` gives the nonnegative expansion of the class).

**Refuted, so not stated as conjectures** (the note, Section 7.3): weight 0 in every frame
(`stanley_sums_note.tex`, Computation 5.7); an attracting diagram in every chamber, and the
attracting diagrams in one orbit of the group (the note, Section 1.4); the dimension criterion for
every triple (it fails, for the dimensions defined with the cells, at
`((2,2,1,1),(2,2,1,1);(3,3,2,2,1,1))`); a Macdonald expansion for the frame torus in some chamber
of every triple (the note, Section 3.3).

**Question B4, not a conjecture** (the note, Section 7.2). If `c_T = 2`, is the cone the cone over
`Gr(3,6)`, over the spinor variety of `D_6` or over the variety of `E_7`, and does a symmetry of the
cone exchange the two coordinates of every box (`δ ∈ monSymm I`)? It is a question, because the
evidence is thin. The evidence is three triples:
`((2,1),(2,1);(3,2,1))` and CASE2 with its image under the exchange of `μ` and `ν`, the irreducible
triples with `c_T = 2` and `|λ| ≤ 10` by the classification of `cores.tex` (verified for
`|λ| ≤ 10` only), and at `((3,2,1),(3,2,1);(4,4,2,2))` only the coefficient was compared. The cone
over `LG(3,6)` is not the cone of a triple with `c_T ≠ 0`: (a) and (b) hold for its torus and it
has 7 boxes, so (O4) `BoxSumsDual` (Proposition 2.1 (2) of the note, by hand) gives `σ = 0`, while a
triple has `ε σ = c_T`.

**The scope of B3.** B3 gives the nonnegativity of `g_T` for the triples of the class it
describes, and for every triple with the same cone and the same division of the coordinates into
`V⁺` and `V⁻`, such as the members of a family. It does not reach a triple where the dimension
criterion fails. Stanley's conjecture 8.3 for every triple needs, besides B3, that every triple
belongs to the class or reduces to one that does, or another argument at the triples outside it.

**What the evidence does not cover** (the note, Section 7.4): for B1 and B2 with `c_T ≥ 3` the
evidence is a computation from the class of the cone, and no chamber of a staircase triple with
`c_T ≥ 3` was computed. It is not known which triples have a torus that separates the boxes.
-/

open MvPolynomial

namespace UnionCorr

namespace FrameSums

noncomputable section

/-! ## Frame data of a triple -/

/-- **Frame data for the triple `(μ, ν; λ)`**: coordinates `coord`, a frame `F`, an ideal `I` (of
the cone `K`), the numbers `f_U` and `f_L` of the boxes with a fixed upper and a fixed lower hook,
and a bijection `β` of the boxes of `F` (named by their upper coordinates) and the fixed boxes with
the `2 N` cells of `μ`, `ν`, `λ`. The box of an upper coordinate `u` has the hook `U_{β u}` in the
diagram of a transversal `A` when `u ∈ A`, and `L_{β u}` otherwise (`upperBoxes`). -/
structure TripleFrame (μ ν lam : YoungDiagram) where
  /-- The coordinates of the frame. -/
  coord : Type
  [instFintype : Fintype coord]
  [instDecidableEq : DecidableEq coord]
  /-- The frame. -/
  F : Frame coord
  /-- The ideal of the cone. -/
  I : Ideal (MvPolynomial coord ℂ)
  /-- The number of boxes with a fixed upper hook. -/
  fU : ℕ
  /-- The number of boxes with a fixed lower hook. -/
  fL : ℕ
  /-- The boxes of the frame and the fixed boxes, as the cells of the triple. -/
  β : {u // u ∈ F.upper} ⊕ (Fin fU ⊕ Fin fL) ≃ StanleySum.Box μ ν lam

attribute [instance] TripleFrame.instFintype TripleFrame.instDecidableEq

variable {μ ν lam : YoungDiagram}

/-- **The class of a chamber sum**: `Σ_A s(A) Π_{b ∈ A'} (U_b + σ) Π_{b ∉ A'} (-L_b + σ)` over the
transversals `A` of the frame, with `A' = upperBoxes F β A` the cells with an upper hook. These are
the products of `DegenerationClass` (`StanleySumDefs.lean`). -/
def TripleFrame.chamberClass (T : TripleFrame μ ν lam) (s : Finset T.coord →₀ ℤ) :
    MvPolynomial TBasis ℚ :=
  ∑ A ∈ transversals T.F, (s A : ℚ) •
    ((∏ b ∈ upperBoxes T.F T.β A, Geo.lin (addDeg (StanleySum.boxU b))) *
      ∏ b ∈ (upperBoxes T.F T.β A)ᶜ, Geo.lin (addDeg (-StanleySum.boxL b)))

/-- **The compatibility of frame data with the triple**: for every generic weight `ω` and every
Stanley expansion `s` of its limit, `s ≥ 0` and `[TC_T] = [V_T] · chamberClass s`. This is
the class comparison of Theorem 1.2 (i), (ii) of `stanley_sums_note.tex`, with the chart
tangent-space factor included. It does not assert that an expansion exists. -/
def TripleFrame.IsCompatible (T : TripleFrame μ ν lam) : Prop :=
  ∀ ω s, IsGeneric T.F T.I ω → IsStanleyExpansion T.F (limit ω T.I) s →
    (∀ A, 0 ≤ s A) ∧ classTC μ ν lam = classTS μ ν lam * T.chamberClass s

/-- Compatibility computes the same Jack pairing in every chamber. Existence of the
expansion is a separate hypothesis. Neither compatibility nor the union-correspondence
formula is needed for the WSG action on the unsigned expansions. -/
theorem TripleFrame.evalJack_chamberClass (T : TripleFrame μ ν lam) (hT : T.IsCompatible)
    (h : HasStanleyExpansions T.F T.I) (τ : Chamber T.F T.I)
    (P : YoungDiagram → SymFun (RatFunc ℚ)) (hP : SymFun.IsJackP jackAlpha P)
    (hsize : lam.size = μ.size + ν.size) :
    evalJack (T.chamberClass (τ.expansion h)) =
      (-1) ^ lam.size * SymFun.jackPair jackAlpha P μ ν lam := by
  refine Quotient.inductionOn τ fun ω => ?_
  let τ := Chamber.ofWeight ω
  change evalJack (T.chamberClass (τ.expansion h)) = _
  have hs := τ.isStanleyExpansion_expansion h
  have hclass := congrArg evalJack (hT ω.val (τ.expansion h) ω.property hs).2
  rw [unionJack P hP μ ν lam hsize, map_mul] at hclass
  apply mul_left_cancel₀ (tangentSpaceNonzero μ ν lam hsize)
  exact hclass.symm.trans (by ac_rfl)

/-- **The torus separates the boxes** (the note, Section 7: hypothesis (a) of Proposition 2.1
holds for it): a grading `wt` of a torus that contains the scalings, a specialization of the frame
grading, for which `I` is homogeneous, with (a) `SeparatesBoxes`. Then the `2 n` weights of the
coordinates are pairwise different, so the frame is the frame of weight vectors of the torus (by
hand). -/
def TripleFrame.HasSeparatingTorus (T : TripleFrame μ ν lam) : Prop :=
  ∃ (G : Type) (wt : T.coord → G →₀ ℤ) (φ : (Option T.coord →₀ ℤ) →+ (G →₀ ℤ)),
    ContainsScalings wt ∧ IsSpecialization T.F wt φ ∧ Geo.IsHomogeneousIdeal wt T.I ∧
      SeparatesBoxes T.F wt (φ (Finsupp.single none 1))

/-- The splitting of the coordinates for the dimension criterion: `true` on the upper
coordinates, whose weights at the triple are upper hooks, and `false` on the lower ones, whose
weights are minus lower hooks. -/
def upperPos {σ : Type*} [Fintype σ] [DecidableEq σ] (F : Frame σ) (k : σ) : Bool :=
  decide (k ∈ F.upper)

/-! ## The parity of the weight (Proposition 5.6 of `stanley_sums_note.tex`) -/

theorem four_dvd_term (s : ℤ) (nL fL N : ℕ) :
    (4 : ℤ) ∣ s - (-1) ^ (fL + N) * ((-1) ^ nL * s) -
      2 * ((-1) ^ (fL + N) * ((-1) ^ nL * s) * ((nL : ℤ) + fL - N)) := by
  have he : (-1 : ℤ) ^ (fL + N) * (-1) ^ nL = (-1) ^ (nL + fL + N) := by
    rw [← pow_add]
    congr 1
    ring
  rcases Nat.even_or_odd (nL + fL + N) with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hP : (-1 : ℤ) ^ (fL + N) * (-1) ^ nL = 1 := by
      rw [he, hj]
      exact Even.neg_one_pow ⟨j, rfl⟩
    have hj' : (nL : ℤ) + fL + N = j + j := by exact_mod_cast hj
    refine ⟨s * (N - j), ?_⟩
    linear_combination (-s - 2 * s * ((nL : ℤ) + fL - N)) * hP + (-2 * s) * hj'
  · have hP : (-1 : ℤ) ^ (fL + N) * (-1) ^ nL = -1 := by
      rw [he, hj]
      exact Odd.neg_one_pow ⟨j, rfl⟩
    have hj' : (nL : ℤ) + fL + N = 2 * j + 1 := by exact_mod_cast hj
    refine ⟨s * (j + 1 - N), ?_⟩
    linear_combination (-s - 2 * s * ((nL : ℤ) + fL - N)) * hP + (2 * s) * hj'

/-- **The parity of the weight of a chamber sum** (proved here; the identity behind
Proposition 5.6 of `stanley_sums_note.tex`). For every frame, all `f_L`, `N` and every `s`,
`2 · stanleyWeight ≡ Σ_A s(A) - ε σ` modulo 4, the sums over the transversals. Each transversal
contributes `s(A) (1 - (-1)^w - 2 (-1)^w w)` with `w = n_L(A) + f_L - N`, and
`1 - (-1)^w - 2 (-1)^w w` is `-2 w` for even `w` and `2 + 2 w` for odd `w`, both divisible by 4.
With `ε σ = c_T` (`SignedSumIsLR`) and `Σ_A s(A) = m_T`, the weight is congruent to
`(m_T - c_T)/2` modulo 2. -/
theorem two_mul_stanleyWeight_modEq {σ : Type*} [Fintype σ] [DecidableEq σ] (F : Frame σ)
    (fL N : ℕ) (s : Finset σ →₀ ℤ) :
    2 * stanleyWeight F fL N s ≡
      (∑ A ∈ transversals F, s A) - stanleySign fL N * signedSum F s [ZMOD 4] := by
  rw [Int.modEq_iff_dvd]
  unfold stanleyWeight stanleyCoeff signedSum signedVal diagWeight stanleySign
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun A _ => four_dvd_term (s A) (nLower F A) fL N

/-! ## Two inputs of A2 -/

/-- **`ε σ = c_T` for every chamber of compatible frame data** (Theorem 1.2 (iv) of
`stanley_sums_note.tex`). Status: in the library, `signedSum_eq_lrCoeff` (`StanleySumCor.lean`)
proves `Σ_A (-1)^{|D(A)|} c_A = c^λ_{μν}` from `JackAtOne` and `DegenerationClass`. The step from
`TripleFrame.IsCompatible` to `DegenerationClass` for `c(A') = s(A)` at `A' = upperBoxes F β A`
(the map `A ↦ A'` is injective on the transversals, and `(-1)^{|D(A')|} s(A) = ε φ(A)` by
`weight_diagOf_upperBoxes`) is not formalized, so this is a `def … : Prop` here. -/
def SignedSumIsLR : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
    ∀ T : TripleFrame μ ν lam, T.IsCompatible →
      ∀ ω s, IsGeneric T.F T.I ω → IsStanleyExpansion T.F (limit ω T.I) s →
        ((stanleySign T.fL lam.size * signedSum T.F s : ℤ) : ℚ) = lrCoeff μ ν lam

/-- **The sum of the multiplicities is the same for every chamber** of all compatible frame data
of a triple: it is the multiplicity `m_T` of the union correspondence at the fixed point of the
triple (the note, Section 7). Status: by hand, not formalized (evaluate the class identity of
`TripleFrame.IsCompatible` at `ε₁ = ε₂ = 0`, `σ = 1`, where every product of `chamberClass` is
`1` and `[TC_T]/[V_T]` is the multiplicity). -/
def MultiplicityConstant : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
    ∀ T T' : TripleFrame μ ν lam, T.IsCompatible → T'.IsCompatible →
      ∀ ω ω' s s', IsGeneric T.F T.I ω → IsGeneric T'.F T'.I ω' →
        IsStanleyExpansion T.F (limit ω T.I) s → IsStanleyExpansion T'.F (limit ω' T'.I) s' →
          ∑ A ∈ transversals T.F, s A = ∑ A ∈ transversals T'.F, s' A

/-! ## For every triple -/

/-- **Conjecture A1, weight 0 exists** (the note, Section 7.1; the brief, Part 5). For every
triple with `|λ| = |μ| + |ν|` there are compatible frame data and a generic weight whose Stanley sum
has weight 0. It is the chamber form of Conjecture 1.7 of arXiv:2401.01582
(`mickler_2401_01582v3_conj_1_7_general_structure_jack`), and implies it through Theorem 1.2 of
`stanley_sums_note.tex` (by hand, not formalized here). Evidence: without the weight it is
Theorem 1.1 of the note; with the weight it holds at `((2,1),(2,1);(3,2,1))` and at CASE2 (by
hand, the note, Section 2.3; not proved in Lean). For the triples with boxes of (arm, leg)
`(1,0)`, `(0,1)`, `(0,0)` a sum of weight 0 exists with a correction term that is not a chamber
sum (`stanley_sums_note.tex`, Proposition 5.4; `StanleySum.WeightCorrection`). Weight 0 in every
frame is false (Computation 5.7 there), so only some frame is asked for. -/
def ConjA1 : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
    ∃ T : TripleFrame μ ν lam, T.IsCompatible ∧
      ∃ ω s, IsGeneric T.F T.I ω ∧ IsStanleyExpansion T.F (limit ω T.I) s ∧
        stanleyWeight T.F T.fL lam.size s = 0

/-- **Conjecture A2, the multiplicity modulo 4** (the note, Section 7.1). For every triple, every
compatible frame data and every chamber, `m_T - c_T` is divisible by 4, where `m_T = Σ_A s(A)`
and `c_T = c^λ_{μν}`. It follows from A1 (`conjA2_of_conjA1`, with `SignedSumIsLR` and
`MultiplicityConstant`). Evidence: `m_T = 42` and `286` against `c_T = 2` at the two examples
`((2,1),(2,1);(3,2,1))` and CASE2; `m_T = 1` at the smooth points, where `c_T = 1`; the staircase
triples with `c_T ≤ 5`, through the weight 0 computed in `positivity_notes.md` 47.2. -/
def ConjA2 : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
    ∀ T : TripleFrame μ ν lam, T.IsCompatible →
      ∀ ω s, IsGeneric T.F T.I ω → IsStanleyExpansion T.F (limit ω T.I) s →
        ∃ k : ℤ, ((∑ A ∈ transversals T.F, s A : ℤ) : ℚ) - lrCoeff μ ν lam = 4 * k

/-- **A2 from A1** (proved here, given `SignedSumIsLR` and `MultiplicityConstant`). A1 gives a
chamber with weight 0, so by `two_mul_stanleyWeight_modEq` its `Σ_A s(A) - ε σ` is divisible by 4.
There `ε σ = c_T`, and `Σ_A s(A)` is the same for every chamber. -/
theorem conjA2_of_conjA1 (h1 : ConjA1) (hc : SignedSumIsLR) (hm : MultiplicityConstant) :
    ConjA2 := by
  intro μ ν lam hs T hT ω s hω hsT
  obtain ⟨T₀, hT₀, ω₀, s₀, hω₀, hs₀, hW⟩ := h1 μ ν lam hs
  have hpar := two_mul_stanleyWeight_modEq T₀.F T₀.fL lam.size s₀
  rw [hW, mul_zero] at hpar
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hpar
  refine ⟨k, ?_⟩
  rw [hm μ ν lam hs T T₀ hT hT₀ ω ω₀ s s₀ hω hω₀ hsT hs₀,
    ← hc μ ν lam hs T₀ hT₀ ω₀ s₀ hω₀ hs₀]
  have hk' : (∑ A ∈ transversals T₀.F, s₀ A) -
      stanleySign T₀.fL lam.size * signedSum T₀.F s₀ = 4 * k := by
    rw [← hk, sub_zero]
  exact_mod_cast hk'

/-- **Conjecture A3, flips away from the attracting diagram** (the note, Section 7.1). For every
triple and every compatible frame data, if a chamber has an attracting diagram `X`, every diagram
of the chamber is reached from `X` by box flips each of which moves one step away from `X`
(`ChambersReachedByFlips`). Evidence: all 912 chambers at `C = 2`, and the 278 chambers computed at
CASE2 that have an attracting diagram (the 250 orbits of the walk and 28 random chambers). No
proof. Connectedness by box flips is (O2) `FlipConnectedOfPrime` (the note, Proposition 1.4). An
attracting diagram in every chamber is false (the note, Section 1.4), so the conjecture is about
the chambers that have one. The evidence is for the torus frames at `C = 2` and CASE2. -/
def ConjA3 : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
    ∀ T : TripleFrame μ ν lam, T.IsCompatible → ChambersReachedByFlips T.F T.I

/-! ## For a triple whose torus separates the boxes -/

/-- **Conjecture B1, weight 0 in every chamber** (the note, Section 7.2). For every triple and every
compatible frame data with a torus that separates the boxes, every chamber has a Stanley sum of
weight 0. Evidence: proved by hand at `((2,1),(2,1);(3,2,1))` (`stanley_sums_note.tex`,
Proposition 4.1) and at CASE2 (`Case2.Case2AllChambers`, from (O4), (O5) of the note), not in Lean;
computed at the staircase triples with `c_T ≤ 5` and their corner triples (`positivity_notes.md`
47.2). For `c_T ≥ 3` the evidence is a computation from the class of the cone; no chamber of a
staircase triple with `c_T ≥ 3` was computed. It is not known which triples have a torus that
separates the boxes. -/
def ConjB1 : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
    ∀ T : TripleFrame μ ν lam, T.IsCompatible → T.HasSeparatingTorus →
      ∀ ω s, IsGeneric T.F T.I ω → IsStanleyExpansion T.F (limit ω T.I) s →
        stanleyWeight T.F T.fL lam.size s = 0

/-- **Conjecture B2, the two sums at a box** (the note, Section 7.2). For every triple and every
compatible frame data with a torus that separates the boxes, every chamber and every box of the
frame, the two sums `ε Φ^U_b` and `ε Φ^L_b` of the Stanley coefficients at the box are 1 and
`c_T - 1`, in some order. Evidence: computed at the staircase triples with `c_T ≤ 5`
(`positivity_notes.md` 47.2); at `((2,1),(2,1);(3,2,1))` and CASE2, where `c_T = 2`, it says 1 and
1, proved by hand (`stanley_sums_note.tex`, Proposition 4.1; `Case2.Case2AllChambers`), not in
Lean. With the count of the fixed hooks B2 gives B1 (the note, Section 7.2). For `c_T ≥ 3` the
evidence is a computation from the class of the cone; no chamber of a staircase triple with
`c_T ≥ 3` was computed. It is not known which triples have a torus that separates the boxes. -/
def ConjB2 : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
    ∀ T : TripleFrame μ ν lam, T.IsCompatible → T.HasSeparatingTorus →
      ∀ ω s, IsGeneric T.F T.I ω → IsStanleyExpansion T.F (limit ω T.I) s →
        ∀ b ∈ T.F.upper,
          (((stanleySign T.fL lam.size * boxSumU T.F s b : ℤ) : ℚ) = 1 ∧
              ((stanleySign T.fL lam.size * boxSumL T.F s b : ℤ) : ℚ) = lrCoeff μ ν lam - 1) ∨
            (((stanleySign T.fL lam.size * boxSumU T.F s b : ℤ) : ℚ) = lrCoeff μ ν lam - 1 ∧
              ((stanleySign T.fL lam.size * boxSumL T.F s b : ℤ) : ℚ) = 1)

/-- **Conjecture B3, the dimension criterion** (the note, Section 7.2). For every triple and every
compatible frame data with a torus that separates the boxes, the dimensions of `K ∩ V⁺` and
`K ∩ V⁻` have the sum `dim K`, where `V⁺` and `V⁻` are the spans of the upper coordinates (whose
weights at the triple are upper hooks) and of the lower coordinates (minus lower hooks):
`krullDim (idealPlus pos I) + krullDim (idealMinus pos I) = krullDim I` with `pos = upperPos F`.
By Proposition 10.2 of `positivity_notes.md` (in Lean `Geo.degeneration_nonneg`, and
`degeneration_nonneg_of_dim_eq` here), B3 gives, for a prime `I` and a chamber of the splitting,
a class of the cone that is a sum with nonnegative integer coefficients of products of weights,
so `g_T` is a nonnegative sum of products of hooks. Evidence: proved for `ν = (2,1^k)`, every `n`
(`positivity_notes.md`, Lemma 10.5; `GeoDimsPlus.lean`, `GeoDimsMinus.lean`), and at CASE2
(`positivity_notes.md`, Section 33). The criterion fails, for the dimensions defined with the
cells, at `((2,2,1,1),(2,2,1,1);(3,3,2,2,1,1))`, where `c_T = 3` (`claimD_report.md`,
Proposition 3), so `HasSeparatingTorus` is part of the conjecture. If that triple has a
separating torus, B3 is false as stated. The scope of B3 is in the module docstring. -/
def ConjB3 : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
    ∀ T : TripleFrame μ ν lam, T.IsCompatible → T.HasSeparatingTorus →
      Geo.krullDim (Geo.idealPlus (upperPos T.F) T.I) +
          Geo.krullDim (Geo.idealMinus (upperPos T.F) T.I) = Geo.krullDim T.I

/-! ## The dimension criterion gives a nonnegative expansion -/

/-- In `WithBot ℕ∞`, two dimensions with a finite sum `n` are natural numbers with the sum `n`. -/
theorem withBot_add_eq_natCast {a b : WithBot ℕ∞} {n : ℕ} (h : a + b = (n : WithBot ℕ∞)) :
    ∃ p q : ℕ, a = (p : WithBot ℕ∞) ∧ b = (q : WithBot ℕ∞) ∧ p + q = n := by
  induction a using WithBot.recBotCoe with
  | bot => simp at h
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => simp at h
    | coe b =>
      have h' : a + b = (n : ℕ∞) := by exact_mod_cast h
      induction a using ENat.recTopCoe with
      | top => simp at h'
      | coe p =>
        induction b using ENat.recTopCoe with
        | top => simp at h'
        | coe q =>
          refine ⟨p, q, rfl, rfl, ?_⟩
          exact_mod_cast h'

/-- **The dimension criterion gives the nonnegative expansion** (proved here, from
`Geo.degeneration_nonneg`). Let `w` be a positive grading, `pos` a splitting of the coordinates
with a chamber `χ`, and `I` a homogeneous prime ideal with `krullDim I = n`. If
`krullDim (idealPlus pos I) + krullDim (idealMinus pos I) = krullDim I` (the form of B3), then
these dimensions are natural numbers `d₊ + d₋ = n`, and `(-1)^{N⁻ - d₋} mdeg w I` is a sum with
coefficients in `ℕ` of products `Π_{m ∈ S} lin (w m) · Π_{m ∈ S'} lin (-w m)` (`N⁻` the number of
negative coordinates), as in `Geo.degeneration_nonneg`. -/
theorem degeneration_nonneg_of_dim_eq {σ G : Type*} [Fintype σ] [DecidableEq σ]
    (w : σ → G →₀ ℤ) (hw : Geo.IsPositiveGrading w) (pos : σ → Bool) (χ : (G →₀ ℤ) →+ ℤ)
    (hχ : Geo.IsChamber w pos χ) (I : Ideal (MvPolynomial σ ℂ))
    (hI : Geo.IsHomogeneousIdeal w I) (hIp : I.IsPrime) (n : ℕ)
    (hn : Geo.krullDim I = (n : WithBot ℕ∞))
    (hB3 : Geo.krullDim (Geo.idealPlus pos I) + Geo.krullDim (Geo.idealMinus pos I) =
      Geo.krullDim I) :
    ∃ dp dm : ℕ, dp + dm = n ∧ ∃ c : Finset σ × Finset σ → ℕ,
      (∀ p, c p ≠ 0 → (∀ m ∈ p.1, pos m = true) ∧ (∀ m ∈ p.2, pos m = false) ∧
        p.1.card + dp = (Finset.univ.filter fun m => pos m = true).card ∧
        p.2.card + dm = (Finset.univ.filter fun m => pos m = false).card) ∧
      ((-1 : ℚ) ^ ((Finset.univ.filter fun m => pos m = false).card - dm)) • Geo.mdeg w I =
        ∑ p : Finset σ × Finset σ,
          (c p : ℚ) • ((∏ m ∈ p.1, Geo.lin (w m)) * ∏ m ∈ p.2, Geo.lin (-w m)) := by
  rw [hn] at hB3
  obtain ⟨dp, dm, hp, hm, hpm⟩ := withBot_add_eq_natCast hB3
  exact ⟨dp, dm, hpm,
    Geo.degeneration_nonneg w hw pos χ hχ I hI hIp dp dm (by rw [hn, hpm]) hp.le hm.le⟩

end

end FrameSums

end UnionCorr
