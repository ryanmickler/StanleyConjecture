import StanleyConj.GenStanleySums
import StanleyConj.GenStanleySumsAction
import StanleyConj.GeoMoments
import StanleyConj.StanleySumDict

/-!
# Observations on the Stanley sums of chambers: definitions and general statements

This file defines the notions for the Stanley sums of the chambers of a frame (box flips, the
distance, the signed value, the sums at a box, the attracting diagram, the scalings and the duality
of a torus, the weight of the Stanley sum of a triple) and states the general observations (O1)–(O6)
about them.

**Sources.** Both are ours and unpublished, in the worktree `blissful-wu-bcf352`, directory
`stanley/hidden_structure_2/`:
* `chamber_sums_observations_lean_brief.md` (version of 9 December 2026), called the brief: Part 1
  (definitions 1–5) and Part 2 ((O1)–(O6), "Not general");
* `case2_stanley_sums_note.md` (version of 9 December 2026, uncommitted), called the note:
  Section 0 (setting), Proposition 1.2 (the action), Corollary 1.3 (the sign rule and the
  equivariance), Proposition 1.4 (connected by box flips), Proposition 2.1 and Corollary 2.2 (the
  weight).

The frame, the transversals, the limits, the generic weights, the Stanley expansions, the
geometric Weyl group of the frame `frameSymm` and its action `act` are those of
`GenStanleySums.lean`. A box is named by its upper coordinate `u_b ∈ F.upper`, and its lower
coordinate is `l_b = F.δ u_b`. A transversal `A` is the set of the coordinates that vanish on the
coordinate subspace `Λ_A`, and `s A` is the multiplicity of `Λ_A` in the limit.

**Definitions** (the brief, Part 1).
* `boxFlip`, `IsBoxFlip`, `transDist`: box flips and the distance (definition 1).
* `nLower`, `signedVal`: the number `n_L(A)` of lower coordinates and `φ(A)` (definition 2).
* `boxSumU`, `boxSumL`, `signedSum`: `Φ^U_b`, `Φ^L_b` and `σ = Σ_A φ(A)` (definition 3).
* `IsAttracting`, `IsChamberAttracting`: the attracting diagram (definition 4), a property that a
  Stanley expansion may have.
* `ReachedByFlips` (definition 5) and `FlipConnected` (the property of (O2)).
* `ContainsScalings`, `IsSpecialization`, `SeparatesBoxes`, `HasDuality`: the setting and the
  hypotheses (a), (b) of (O3)–(O5). `dualMap`: the algebra map of the involution
  `θ(x) = (v(x)/d)·c - x` with rational coefficients.
* `diagWeight`, `stanleySign`, `stanleyCoeff`, `stanleyWeight`: the Stanley sum of a triple and
  its weight, for (O5). `upperBoxes`: the boxes of the triple with an upper hook in the diagram
  of a transversal, for a bijection of the boxes of the frame and the fixed boxes with the cells.
* `NoPositiveCocharacter`: the property of (C4′).

**Statements** (each a `def … : Prop`).
* Proved here: `boxSumU_add_boxSumL` (the remark in definition 3), `IsAttracting.unique`,
  `ContainsScalings.isPositiveGrading`, `IsSpecialization.add_δ`, (O1) `SignRule` as `signRule`,
  (O6) `AttractingEquivariant` as `attractingEquivariant_of` from (A4) `ExpansionComp`, its
  consequence `AttractingStabilizer` as `attractingStabilizer_of` from (A4) and `ExpansionUnique`,
  both unconditionally as `attractingEquivariant` and `attractingStabilizer` (with
  `expansionComp_holds` and `expansionUnique_holds`, `GenStanleySumsAction.lean`), and
  `map_eq_of_act_eq`. For (b): `dualMap_lin_wt` (`θ(wt k) = wt(δ k)`), `dualMap_dualMap`
  (`θ` is an involution), `dualMap_mdeg_eq_of_mem_monSymm` and `hasDuality_of_mem_monSymm` (if
  `δ ∈ monSymm I`, then `θ` fixes the class, so (b) holds). For the weight:
  `weight_diagOf_upperBoxes` (the weight of the diagram of `A` is `n_L(A) + f_L - N`, from
  `StanleySum.dictWeight`).
* Not proved here: `OpenChamberStable` (the note, Section 0), (O2) `FlipConnectedOfPrime`,
  (O3) `BoxSumsConstant`, (O4) `BoxSumsDual`, (O5) `WeightOfSum`.
* An observed property, not proved: `ChambersReachedByFlips`. The existence of an attracting
  diagram in every chamber is false (the brief, "Not general"), so it is not stated as a property
  of a frame.
-/

open MvPolynomial

namespace UnionCorr

namespace FrameSums

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-! ## Part 1: definitions -/

/-- **The box flip** (the brief, Part 1, definition 1): for a transversal `A` and `k ∈ A`, the set
`(A \ {k}) ∪ {δ k}`, in which the coordinate `k` of its box is replaced by the other coordinate
`δ k`. -/
def boxFlip (F : Frame σ) (A : Finset σ) (k : σ) : Finset σ := insert (F.δ k) (A.erase k)

/-- `A'` is a box flip of `A`: `A' = boxFlip F A k` for some `k ∈ A`. -/
def IsBoxFlip (F : Frame σ) (A A' : Finset σ) : Prop := ∃ k ∈ A, A' = boxFlip F A k

/-- **The distance of two transversals** (the brief, Part 1, definition 1): the number of boxes in
which they differ. A box is counted by its upper coordinate `u`, and the two transversals differ in
it when `u` lies in exactly one of them. -/
def transDist (F : Frame σ) (A A' : Finset σ) : ℕ :=
  (F.upper.filter fun u => ¬ (u ∈ A ↔ u ∈ A')).card

/-- **The number `n_L(A)` of lower coordinates of `A`** (the brief, Part 1, definition 2): the
elements of `A` outside `F.upper`. -/
def nLower (F : Frame σ) (A : Finset σ) : ℕ := (A.filter fun k => k ∉ F.upper).card

/-- For a transversal, the lower coordinates in `A` correspond, by `δ`, to the upper coordinates
outside `A` (proved here). -/
theorem nLower_eq (F : Frame σ) {A : Finset σ} (hA : IsTransversal F A) :
    nLower F A = (F.upper.filter fun u => u ∉ A).card := by
  unfold nLower
  refine Finset.card_nbij' F.δ F.δ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter] at hk ⊢
    exact ⟨(F.mem_upper (F.δ k)).2 (by rw [F.δ_δ]; exact hk.2), (hA k).1 hk.1⟩
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter] at hu ⊢
    refine ⟨?_, (F.mem_upper u).1 hu.1⟩
    by_contra h
    exact hu.2 ((hA u).2 h)
  · intro k _
    exact F.δ_δ k
  · intro u _
    exact F.δ_δ u

/-- **The signed value** `φ(A) := (-1)^{n_L(A)} s(A)` (the brief, Part 1, definition 2; the note,
Section 0). For the Stanley sum of a triple, the coefficient of the diagram of `A` is
`ε φ(A)` with `ε = (-1)^{f_L - N}` (`stanleyCoeff`). -/
def signedVal (F : Frame σ) (s : Finset σ →₀ ℤ) (A : Finset σ) : ℤ := (-1) ^ nLower F A * s A

/-- **The sum `Φ^U_b(s)` at the box of `b`** (the brief, Part 1, definition 3; the note,
Section 0): the sum of `φ(A)` over the transversals `A` that contain `b`. For `b = u_b ∈ F.upper`
it is the note's `Φ^U_b`. -/
def boxSumU (F : Frame σ) (s : Finset σ →₀ ℤ) (b : σ) : ℤ :=
  ∑ A ∈ (transversals F).filter (fun A => b ∈ A), signedVal F s A

/-- **The sum `Φ^L_b(s)` at the box of `b`** (the brief, Part 1, definition 3; the note,
Section 0): the sum of `φ(A)` over the transversals `A` that contain `δ b`. For `b = u_b` it is
the note's `Φ^L_b`. -/
def boxSumL (F : Frame σ) (s : Finset σ →₀ ℤ) (b : σ) : ℤ :=
  ∑ A ∈ (transversals F).filter (fun A => F.δ b ∈ A), signedVal F s A

/-- **The signed sum** `σ = Σ_A φ(A)` over the transversals (the note, Section 0). -/
def signedSum (F : Frame σ) (s : Finset σ →₀ ℤ) : ℤ := ∑ A ∈ transversals F, signedVal F s A

/-- **`Φ^U_b + Φ^L_b = σ`** for every coordinate `b` (the brief, Part 1, definition 3; proved
here): a transversal contains exactly one of `b` and `δ b`. -/
theorem boxSumU_add_boxSumL (F : Frame σ) (s : Finset σ →₀ ℤ) (b : σ) :
    boxSumU F s b + boxSumL F s b = signedSum F s := by
  unfold boxSumU boxSumL signedSum
  rw [← Finset.sum_filter_add_sum_filter_not (transversals F) (fun A => b ∈ A)]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext A
  simp only [Finset.mem_filter, transversals, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hA, h⟩
    exact ⟨hA, fun hb => (hA b).1 hb h⟩
  · rintro ⟨hA, h⟩
    refine ⟨hA, ?_⟩
    by_contra h'
    exact h ((hA b).2 h')

/-- **The attracting diagram** (the brief, Part 1, definition 4; the note, Section 0). `X` is the
attracting diagram of `s` if `X` is a transversal and `s(A) < s(X)` for every transversal `A ≠ X`,
that is, `X` is the only diagram of the largest multiplicity. It is a property that a Stanley
expansion may have, and there is at most one such `X` (`IsAttracting.unique`).

That one diagram has the largest multiplicity is observed, not proved: it holds in all 912
chambers at `C = 2`, in the 250 orbits of the walk at CASE2, and in 28 of 30 random chambers at
CASE2 outside the walk. In the other 2, two diagrams at distance 3 have the largest multiplicity
(the note, Section 1.4; the brief, "Not general"), so not every chamber has an attracting diagram.
The name does not mean the attracting set of the one-parameter subgroup of the weight of the
chamber: at `C = 2` and at CASE2 no one-parameter subgroup of the torus `H` that is trivial on `c`
is positive on the weights of the coordinates that do not vanish on the subspace of `X`
(`NoPositiveCocharacter`; the brief, (C4′); computed). The paper "Hidden structure" calls the `X`
of its sum the reference diagram. -/
def IsAttracting (F : Frame σ) (s : Finset σ →₀ ℤ) (X : Finset σ) : Prop :=
  IsTransversal F X ∧ ∀ A, IsTransversal F A → A ≠ X → s A < s X

/-- **The attracting diagram is unique** (proved here): two attracting diagrams `X ≠ X'` of `s`
would give `s(X') < s(X)` and `s(X) < s(X')`. -/
theorem IsAttracting.unique {F : Frame σ} {s : Finset σ →₀ ℤ} {X X' : Finset σ}
    (h : IsAttracting F s X) (h' : IsAttracting F s X') : X = X' := by
  by_contra hne
  exact lt_asymm (h.2 X' h'.1 (Ne.symm hne)) (h'.2 X h.1 hne)

/-- **`X` is the attracting diagram of the chamber of `ω`**: some Stanley expansion of the limit of
`ω` has the attracting diagram `X`. By `ExpansionUnique` (proved, `expansionUnique_holds`) the
limit has at most one Stanley expansion. Not every chamber has an attracting diagram
(`IsAttracting`). -/
def IsChamberAttracting (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) (ω : σ → ℕ)
    (X : Finset σ) : Prop :=
  ∃ s, IsStanleyExpansion F (limit ω I) s ∧ IsAttracting F s X

/-- **Reached by flips away from `X`** (the brief, Part 1, definition 5; the note, Section 1.4):
every transversal `A ≠ X` with `s(A) ≠ 0` has a box flip `A'` with `s(A') ≠ 0` whose distance from
`X` is one less than that of `A`. -/
def ReachedByFlips (F : Frame σ) (s : Finset σ →₀ ℤ) (X : Finset σ) : Prop :=
  ∀ A, IsTransversal F A → A ≠ X → s A ≠ 0 →
    ∃ k ∈ A, s (boxFlip F A k) ≠ 0 ∧ transDist F (boxFlip F A k) X + 1 = transDist F A X

/-- **Connected by box flips** (the brief, (O2); the note, Proposition 1.4): any two transversals
`A`, `B` with `s(A) ≠ 0` and `s(B) ≠ 0` are joined by a sequence of box flips in which every
transversal has a nonzero value. -/
def FlipConnected (F : Frame σ) (s : Finset σ →₀ ℤ) : Prop :=
  ∀ A B, IsTransversal F A → IsTransversal F B → s A ≠ 0 → s B ≠ 0 →
    Relation.ReflTransGen (fun C D => s D ≠ 0 ∧ IsBoxFlip F C D) A B

/-- **No one-parameter subgroup trivial on `c` is positive on the coordinates outside `X`** (the
brief, (C4′); `code/positivity_attracting_diagram_halfspace.py`): there is no homomorphism
`v : (G →₀ ℤ) → ℤ` with `v(c) = 0` and `v(wt k) > 0` for every coordinate `k ∉ X`. The coordinates
outside `X` are those that do not vanish on the subspace of `X`. The script asks for a rational
`v` on the weights modulo `c`; a rational solution exists exactly when an integral one does. -/
def NoPositiveCocharacter {G : Type*} (wt : σ → G →₀ ℤ) (c : G →₀ ℤ) (X : Finset σ) : Prop :=
  ¬ ∃ v : (G →₀ ℤ) →+ ℤ, v c = 0 ∧ ∀ k, k ∉ X → 0 < v (wt k)

/-! ## The setting of (O3)–(O5) -/

/-- **The torus `H` contains the scalings** (the note, Section 0): there are a homomorphism
`v : (G →₀ ℤ) → ℤ` and an integer `d > 0` with `v(wt k) = d` for every coordinate `k`. Then `v/d` is
a cocharacter of `H` with rational coefficients that acts on every coordinate with the weight `1`,
the scalings. An integral cocharacter with `d = 1` need not exist:
at `C = 2`, with the weights `plWt` of the coordinates in the characters of the maximal torus of
`GL_6` (the sums of three of the six characters), `v(plWt m) = 1` for all 3-subsets forces
`v(e_i) = 1/3`, so `d = 3` there (`FrameSums.C2.c2ContainsScalings`, `S6StanleySumsObs.lean`).

In (O3)–(O5) this hypothesis is used for two things: it makes `wt` positive
(`ContainsScalings.isPositiveGrading`), so that (A2) `ClassOfExpansion` applies, and it gives the
involution `θ(x) = (v(x)/d)·c - x` of (b) (`dualMap`, `hasDuality_of_mem_monSymm`). -/
def ContainsScalings {G : Type*} (wt : σ → G →₀ ℤ) : Prop :=
  ∃ (v : (G →₀ ℤ) →+ ℤ) (d : ℤ), 0 < d ∧ ∀ k, v (wt k) = d

omit [Fintype σ] [DecidableEq σ] in
/-- A grading whose torus contains the scalings is positive (proved here): `v(wt k) = d > 0`. -/
theorem ContainsScalings.isPositiveGrading {G : Type*} {wt : σ → G →₀ ℤ}
    (h : ContainsScalings wt) : Geo.IsPositiveGrading wt := by
  obtain ⟨v, d, hd, hv⟩ := h
  exact ⟨v, fun k => by rw [hv k]; exact hd⟩

/-- **`wt` is a specialization of the frame grading** by the homomorphism `φ` of the character
lattices: `wt k = φ (frameWt F k)` for every coordinate `k`. Then
`wt k + wt (δ k) = φ (c_frame) =: c` for every `k`, with `c_frame = Finsupp.single none 1`
(`IsSpecialization.add_δ`). -/
def IsSpecialization (F : Frame σ) {G : Type*} (wt : σ → G →₀ ℤ)
    (φ : (Option σ →₀ ℤ) →+ (G →₀ ℤ)) : Prop :=
  ∀ k, wt k = φ (frameWt F k)

/-- **The weights of the two coordinates of a box have the sum `c = φ(c_frame)`** (proved here):
`frameWt F k + frameWt F (δ k) = c_frame`. -/
theorem IsSpecialization.add_δ {F : Frame σ} {G : Type*} {wt : σ → G →₀ ℤ}
    {φ : (Option σ →₀ ℤ) →+ (G →₀ ℤ)} (hφ : IsSpecialization F wt φ) (k : σ) :
    wt k + wt (F.δ k) = φ (Finsupp.single none 1) := by
  rw [hφ k, hφ (F.δ k), ← map_add]
  congr 1
  unfold frameWt
  by_cases hk : k ∈ F.upper
  · have h' : F.δ k ∉ F.upper := (F.mem_upper k).1 hk
    rw [if_pos hk, if_neg h', F.δ_δ]
    abel
  · have h' : F.δ k ∈ F.upper := by
      by_contra h
      exact hk ((F.mem_upper k).2 h)
    rw [if_neg hk, if_pos h']
    abel

/-- **The specialization with given `c` and weights**: the homomorphism of the character lattices
that sends `c_frame` to `c` and `t_k` to `wt k`. -/
def specMap {G : Type*} (wt : σ → G →₀ ℤ) (c : G →₀ ℤ) : (Option σ →₀ ℤ) →+ (G →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun o : Option σ => o.elim c wt).toAddMonoidHom

/-- **`specMap wt c` is a specialization** (proved here) when the weights of the two coordinates of
every box have the sum `c`. -/
theorem isSpecialization_specMap (F : Frame σ) {G : Type*} (wt : σ → G →₀ ℤ) (c : G →₀ ℤ)
    (h : ∀ k, wt k + wt (F.δ k) = c) : IsSpecialization F wt (specMap wt c) := by
  intro k
  unfold frameWt
  by_cases hk : k ∈ F.upper
  · rw [if_pos hk]
    simp [specMap, Finsupp.linearCombination_single]
  · rw [if_neg hk, map_sub]
    simp only [specMap, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_smul,
      Option.elim]
    rw [← h (F.δ k), F.δ_δ]
    abel

/-- **Hypothesis (a)** (the note, Proposition 2.1; the brief, (O3)): modulo `c`, the weights of the
upper coordinates are nonzero and pairwise non-proportional. Stated as linear independence over
`ℤ` in the torsion-free lattice `G →₀ ℤ`, which is linear independence over `ℚ` after tensoring:
`c, wt b` are independent for every `b ∈ upper`, and `c, wt b, wt b'` are independent for
`b ≠ b'` in `upper`. The note's restriction to the hyperplane `c = 0` of the Lie algebra is the
quotient by `ℚ c`. -/
def SeparatesBoxes (F : Frame σ) {G : Type*} (wt : σ → G →₀ ℤ) (c : G →₀ ℤ) : Prop :=
  (∀ b ∈ F.upper, LinearIndependent ℤ ![c, wt b]) ∧
    ∀ b ∈ F.upper, ∀ b' ∈ F.upper, b ≠ b' → LinearIndependent ℤ ![c, wt b, wt b']

/-- **Hypothesis (b)** (the note, Proposition 2.1 (2)): an algebra endomorphism `Θ` of
`ℚ[G] = Sym(G →₀ ℤ) ⊗ ℚ` with `Θ (lin (wt k)) = lin (wt (δ k))` for every coordinate `k`, which
fixes the class `mdeg wt I`. The invariance is stated for an algebra map of `MvPolynomial G ℚ`, as
in (I2) `WeylInv.ClassPWeylInvariance` (`S6WeylInvariance.lean`), so that `θ` may have rational
coefficients.

The note asks for a linear automorphism `θ` of the characters with rational coefficients with
`θ(c) = c`, `θ(t_b) = c - t_b` and `θ[K] = [K]`; its algebra map is such a `Θ`. The proof of
Proposition 2.1 (2) applies `θ` to the expansion of `[K]` and uses only that it is a ring map with
`θ(c) = c` and `θ(t_b) = c - t_b`; here `Θ (lin c) = lin c` follows from the condition on the
weights when there is a box. The canonical choice is the rational involution
`θ(x) = (v(x)/d)·c - x` (`dualMap`), with `v`, `d` from `ContainsScalings`, and
`hasDuality_of_mem_monSymm` proves (b) with it when `δ ∈ monSymm I` (the brief's form of (b)). -/
def HasDuality (F : Frame σ) {G : Type*} (wt : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) :
    Prop :=
  ∃ Θ : MvPolynomial G ℚ →ₐ[ℚ] MvPolynomial G ℚ,
    (∀ k, Θ (Geo.lin (wt k)) = Geo.lin (wt (F.δ k))) ∧ Θ (Geo.mdeg wt I) = Geo.mdeg wt I

/-! ## The canonical involution of (b) -/

section Duality

variable {G : Type*}

/-- **The algebra map of the involution `θ(x) = (v(x)/d)·c - x`** of the characters, with rational
coefficients: `X g ↦ (v(e_g)/d) · lin c - X g`. On the linear forms it is
`lin x ↦ (v(x)/d) · lin c - lin x` (`dualMap_lin`). -/
def dualMap (v : (G →₀ ℤ) →+ ℤ) (d : ℤ) (c : G →₀ ℤ) :
    MvPolynomial G ℚ →ₐ[ℚ] MvPolynomial G ℚ :=
  aeval fun g => C ((v (Finsupp.single g 1) : ℚ) / d) * Geo.lin c - X g

theorem dualMap_X (v : (G →₀ ℤ) →+ ℤ) (d : ℤ) (c : G →₀ ℤ) (g : G) :
    dualMap v d c (X g) = C ((v (Finsupp.single g 1) : ℚ) / d) * Geo.lin c - X g := by
  simp [dualMap]

/-- **`dualMap` on a linear form** (proved here): `lin x ↦ (v(x)/d) · lin c - lin x`. -/
theorem dualMap_lin (v : (G →₀ ℤ) →+ ℤ) (d : ℤ) (c x : G →₀ ℤ) :
    dualMap v d c (Geo.lin x) = C ((v x : ℚ) / d) * Geo.lin c - Geo.lin x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [Geo.JackWalls.lin_zero]
  | add x y hx hy =>
    rw [Geo.JackWalls.lin_add, map_add, hx, hy, map_add, Int.cast_add, add_div, C_add]
    ring
  | single g n =>
    have h1 : v (Finsupp.single g n) = n * v (Finsupp.single g 1) := by
      rw [← smul_eq_mul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [Geo.JackWalls.lin_single, map_mul, algHom_C, dualMap_X, h1, Int.cast_mul, mul_div_assoc,
      C_mul, MvPolynomial.algebraMap_eq]
    ring

/-- **`θ(wt k) = wt(δ k)`** (proved here): if `v(wt k) = d ≠ 0` and `wt k + wt (δ k) = c`, then
`θ(wt k) = c - wt k = wt (δ k)`. -/
theorem dualMap_lin_wt (F : Frame σ) (wt : σ → G →₀ ℤ)
    (v : (G →₀ ℤ) →+ ℤ) (d : ℤ) (c : G →₀ ℤ) (hd : d ≠ 0) (hv : ∀ k, v (wt k) = d)
    (hwc : ∀ k, wt k + wt (F.δ k) = c) (k : σ) :
    dualMap v d c (Geo.lin (wt k)) = Geo.lin (wt (F.δ k)) := by
  have hq : ((d : ℤ) : ℚ) / d = 1 := div_self (Int.cast_ne_zero.2 hd)
  rw [dualMap_lin, hv, hq, C_1, one_mul, ← hwc k, Geo.JackWalls.lin_add]
  ring

/-- **`θ` is an involution** (proved here) when `v(c) = 2 d` and `d ≠ 0`, since then
`θ(lin c) = lin c`. -/
theorem dualMap_dualMap (v : (G →₀ ℤ) →+ ℤ) (d : ℤ) (c : G →₀ ℤ) (hd : d ≠ 0)
    (hvc : v c = 2 * d) (p : MvPolynomial G ℚ) : dualMap v d c (dualMap v d c p) = p := by
  have h2 : ((2 * d : ℤ) : ℚ) / d = 2 := by
    rw [Int.cast_mul, Int.cast_ofNat, mul_div_assoc, div_self (Int.cast_ne_zero.2 hd), mul_one]
  have hc : dualMap v d c (Geo.lin c) = Geo.lin c := by
    rw [dualMap_lin, hvc, h2, map_ofNat C 2]
    ring
  have h : (dualMap v d c).comp (dualMap v d c) = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro g
    rw [AlgHom.comp_apply, dualMap_X, map_sub, map_mul, algHom_C, hc, dualMap_X,
      AlgHom.id_apply, MvPolynomial.algebraMap_eq]
    ring
  exact AlgHom.congr_fun h p

/-- **The involution on the degrees**: `γ ↦ (v(γ)/d)·c - γ` when `d` divides `v(γ)`, and `γ`
otherwise. On the degrees with `d ∣ v(γ)` it is `θ`, with integer coefficients. -/
def dualDeg (v : (G →₀ ℤ) →+ ℤ) (d : ℤ) (c γ : G →₀ ℤ) : G →₀ ℤ :=
  if d ∣ v γ then (v γ / d) • c - γ else γ

theorem dualDeg_of_eq {v : (G →₀ ℤ) →+ ℤ} {d : ℤ} {c γ : G →₀ ℤ} {q : ℤ} (hd : d ≠ 0)
    (h : v γ = d * q) : dualDeg v d c γ = q • c - γ := by
  rw [dualDeg, if_pos ⟨q, h⟩, h, Int.mul_ediv_cancel_left _ hd]

theorem v_dualDeg {v : (G →₀ ℤ) →+ ℤ} {d : ℤ} {c : G →₀ ℤ} (hd : d ≠ 0) (hvc : v c = 2 * d)
    (γ : G →₀ ℤ) : v (dualDeg v d c γ) = v γ := by
  by_cases h : d ∣ v γ
  · obtain ⟨q, hq⟩ := h
    rw [dualDeg_of_eq hd hq, map_sub, map_zsmul, hvc, hq, smul_eq_mul]
    ring
  · rw [dualDeg, if_neg h]

theorem dualDeg_involutive {v : (G →₀ ℤ) →+ ℤ} {d : ℤ} {c : G →₀ ℤ} (hd : d ≠ 0)
    (hvc : v c = 2 * d) : Function.Involutive (dualDeg v d c) := by
  intro γ
  by_cases h : d ∣ v γ
  · obtain ⟨q, hq⟩ := h
    have h2 : v (dualDeg v d c γ) = d * q := by rw [v_dualDeg hd hvc, hq]
    rw [dualDeg_of_eq hd h2, dualDeg_of_eq hd hq, sub_sub_cancel]
  · have h1 : dualDeg v d c γ = γ := by rw [dualDeg, if_neg h]
    rw [h1, h1]

/-- **If `δ ∈ monSymm I`, then `θ` fixes the class** (proved here). Let `v(wt k) = d > 0` for every
coordinate, `wt k + wt (δ k) = c` and `v(c) = 2 d`. If some nonzero scalars `a` make
`monHom δ a` map `I` into `I`, then `dualMap v d c` fixes `mdeg wt I`.

The lemma `MonSymm.linMap_mdeg_eq_of_monHom` (`GenMonSymmClass.lean`) needs an integral bijection
of the whole lattice, and `θ` is integral only on the subgroup `L` of the degrees `γ` with
`d ∣ v(γ)`, which contains the weights. So the proof applies the more general
`MonSymm.mdeg_twist_of_map_le` (`GenMonSymmLemmas.lean`) with `e = δ`, this `L`, the bijection
`dualDeg` of the degrees (`θ` on `L`, the identity outside `L`) and the injective algebra map
`dualMap`, which sends `lin γ` to `lin (dualDeg γ)` for `γ ∈ L`. -/
theorem dualMap_mdeg_eq_of_mem_monSymm (F : Frame σ)
    (wt : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) (v : (G →₀ ℤ) →+ ℤ) (d : ℤ)
    (c : G →₀ ℤ) (hd : 0 < d) (hv : ∀ k, v (wt k) = d) (hwc : ∀ k, wt k + wt (F.δ k) = c)
    (hvc : v c = 2 * d) (hδ : F.δ ∈ MonSymm.monSymm I) :
    dualMap v d c (Geo.mdeg wt I) = Geo.mdeg wt I := by
  have hd0 : d ≠ 0 := hd.ne'
  obtain ⟨a, ha, hI⟩ := hδ
  set L : AddSubgroup (G →₀ ℤ) := (AddSubgroup.zmultiples d).comap v with hLdef
  have hL : ∀ γ, γ ∈ L ↔ d ∣ v γ := fun γ => by
    rw [hLdef, AddSubgroup.mem_comap, Int.mem_zmultiples_iff]
  refine MonSymm.mdeg_twist_of_map_le wt F.δ a ha I hI L
    (fun m => (hL _).2 ⟨1, by rw [hv, mul_one]⟩) (dualDeg v d c)
    (dualDeg_involutive hd0 hvc).bijective ?_ ?_ ?_ (dualMap v d c)
    (Function.LeftInverse.injective (dualMap_dualMap v d c hd0 hvc)) ?_
  · intro γ
    rw [hL, hL, v_dualDeg hd0 hvc]
  · rw [dualDeg_of_eq hd0 (q := 0) (by simp), zero_smul, sub_zero]
  · intro γ hγ m
    obtain ⟨q, hq⟩ := (hL γ).1 hγ
    have h2 : v (γ - wt m) = d * (q - 1) := by
      rw [map_sub, hv, hq]
      ring
    rw [dualDeg_of_eq hd0 h2, dualDeg_of_eq hd0 hq, ← hwc m, sub_smul, one_smul]
    abel
  · intro γ hγ
    obtain ⟨q, hq⟩ := (hL γ).1 hγ
    have hq' : ((v γ : ℤ) : ℚ) / d = q := by
      rw [hq, Int.cast_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hd0 : (d : ℚ) ≠ 0)]
    rw [dualMap_lin, dualDeg_of_eq hd0 hq, Geo.JackWalls.lin_sub, Geo.JackWalls.lin_zsmul, hq']

/-- **(b) from `δ ∈ monSymm I`** (proved here): if the torus contains the scalings (`v`, `d`),
`wt` is a specialization of the frame grading and `δ ∈ monSymm I`, then (b) holds with the
canonical involution `θ(x) = (v(x)/d)·c - x`, `c = φ(c_frame)`: `θ(wt k) = wt (δ k)`
(`dualMap_lin_wt`) because `v(c) = 2 d`, and `θ` fixes the class
(`dualMap_mdeg_eq_of_mem_monSymm`). Without coordinates the identity map is a witness. -/
theorem hasDuality_of_mem_monSymm (F : Frame σ) (wt : σ → G →₀ ℤ)
    (φ : (Option σ →₀ ℤ) →+ (G →₀ ℤ)) (I : Ideal (MvPolynomial σ ℂ))
    (hS : ContainsScalings wt) (hφ : IsSpecialization F wt φ) (hδ : F.δ ∈ MonSymm.monSymm I) :
    HasDuality F wt I := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨k₀⟩⟩
  · exact ⟨AlgHom.id ℚ _, fun k => isEmptyElim k, rfl⟩
  · obtain ⟨v, d, hd, hv⟩ := hS
    have hwc := hφ.add_δ
    have hvc : v (φ (Finsupp.single none 1)) = 2 * d := by
      rw [← hwc k₀, map_add, hv, hv]
      ring
    exact ⟨dualMap v d _, dualMap_lin_wt F wt v d _ hd.ne' hv hwc,
      dualMap_mdeg_eq_of_mem_monSymm F wt I v d _ hd hv hwc hvc hδ⟩

end Duality

/-! ## The Stanley sum of a triple -/

/-- **The weight of the diagram of `A` in the Stanley sum of a triple** (the note, Section 0 and
Corollary 2.2): the triple has `2 N` boxes, the `n` boxes of the frame and `f_U + f_L` boxes with
the same hook in every diagram, `f_L` of them lower. The weight is the number of lower hooks minus
`N`, that is `n_L(A) + f_L - N`. With the library's conventions it is `weight (diagOf A')`, for
`A'` the set of the boxes with an upper hook (`weight_diagOf_upperBoxes`). -/
def diagWeight (F : Frame σ) (fL N : ℕ) (A : Finset σ) : ℤ := (nLower F A : ℤ) + fL - N

/-- **Which boxes have an upper hook** in the diagram of `A`: the box of `u ∈ F.upper` when
`u ∈ A`, the `f_U` fixed upper boxes always, and the `f_L` fixed lower boxes never. -/
def hasUpperHook (F : Frame σ) (fU fL : ℕ) (A : Finset σ) :
    {u // u ∈ F.upper} ⊕ (Fin fU ⊕ Fin fL) → Bool :=
  Sum.elim (fun u => decide ((u : σ) ∈ A)) (Sum.elim (fun _ => true) (fun _ => false))

/-- **The boxes of the triple with an upper hook** in the diagram of `A`, for a bijection `β` of
the boxes of the frame (named by their upper coordinates) and the fixed boxes with the boxes `B`
of the triple. -/
def upperBoxes (F : Frame σ) {fU fL : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (β : {u // u ∈ F.upper} ⊕ (Fin fU ⊕ Fin fL) ≃ B) (A : Finset σ) : Finset B :=
  Finset.univ.filter fun b => hasUpperHook F fU fL A (β.symm b) = true

/-- For a transversal `A`, the boxes with a lower hook are the `n_L(A)` boxes of the frame whose
lower coordinate lies in `A` and the `f_L` fixed lower boxes (proved here). -/
theorem card_compl_upperBoxes (F : Frame σ) {fU fL : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (β : {u // u ∈ F.upper} ⊕ (Fin fU ⊕ Fin fL) ≃ B) {A : Finset σ} (hA : IsTransversal F A) :
    (upperBoxes F β A)ᶜ.card = nLower F A + fL := by
  have h1 : (upperBoxes F β A)ᶜ =
      Finset.univ.filter fun b => hasUpperHook F fU fL A (β.symm b) = false := by
    ext b
    simp [upperBoxes]
  rw [h1, Finset.card_filter, ← Equiv.sum_comp β]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hasUpperHook, Sum.elim_inl, Sum.elim_inr, Bool.true_eq_false, if_false,
    Finset.sum_const_zero, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, zero_add, decide_eq_false_iff_not]
  rw [nLower_eq F hA, Finset.card_filter]
  congr 1
  exact Finset.sum_coe_sort F.upper (fun u => if u ∉ A then 1 else 0)

/-- **The weight of the diagram of `A`** (proved here, from `StanleySum.dictWeight`; the
dictionary `|D(A)| = (number of lower hooks) - N` of `stanley_sums_note.tex`, proof of
Theorem 1.2 (iii)). For every bijection `β` of the boxes of the frame and the `f_U + f_L` fixed
boxes with the boxes of the triple `(μ, ν; λ)`, and every transversal `A`, the diagram
`D(A') = diagOf A'` of the set `A'` of the boxes with an upper hook has the weight
`n_L(A) + f_L - N` with `N = |λ|`. In the Stanley sum of a chamber `β` sends a box of the frame to
the cell whose upper hook is the weight of its upper coordinate; the weight identity holds for
every `β`. -/
theorem weight_diagOf_upperBoxes (F : Frame σ) {μ ν lam : YoungDiagram} {fU fL : ℕ}
    (β : {u // u ∈ F.upper} ⊕ (Fin fU ⊕ Fin fL) ≃ StanleySum.Box μ ν lam) {A : Finset σ}
    (hA : IsTransversal F A) :
    StanleyDiagram.weight (StanleySum.diagOf (upperBoxes F β A)) = diagWeight F fL lam.size A := by
  rw [StanleySum.dictWeight, card_compl_upperBoxes F β hA, diagWeight]
  push_cast
  ring

/-- **The sign `ε = (-1)^{f_L - N}`** of the note, Section 0, written `(-1)^{f_L + N}`, which has
the same value. -/
def stanleySign (fL N : ℕ) : ℤ := (-1) ^ (fL + N)

/-- **The Stanley coefficient of the diagram of `A`** (the note, Section 0): `ε φ(A)`, the
coefficient in the Stanley sum of Theorem 1.2 (iii) of `stanley_sums_note.tex`. By Theorem 1.2
(iv) there, the coefficients have the sum `ε σ = c_T`. In the library this is
`signedSum_eq_lrCoeff` (`StanleySumCor.lean`), proved from the hypotheses `JackAtOne` and
`DegenerationClass` for the multiplicities on all `2 N` boxes of the triple. -/
def stanleyCoeff (F : Frame σ) (fL N : ℕ) (s : Finset σ →₀ ℤ) (A : Finset σ) : ℤ :=
  stanleySign fL N * signedVal F s A

/-- **The weight of the Stanley sum** `Σ_A ε φ(A) (n_L(A) + f_L - N)` (the note, Corollary 2.2). -/
def stanleyWeight (F : Frame σ) (fL N : ℕ) (s : Finset σ →₀ ℤ) : ℤ :=
  ∑ A ∈ transversals F, stanleyCoeff F fL N s A * diagWeight F fL N A

/-! ## Part 2: general statements -/

/-- **The limit in an open chamber is stable under the frame torus** (the note, Section 0). Let `I`
be homogeneous for the total degree. If a frame weight `ω` has the same limit as `m ω + v` for
every frame weight `v` and every large `m`, then the limit of `ω` is homogeneous for the frame
grading, that is, `ω` is generic (`IsGeneric`). Status: by hand in the note (the ideal of the limit
is the same on an open set of one-parameter subgroups, so it is homogeneous for all of them), not
proved in Lean. -/
def OpenChamberStable (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) : Prop :=
  Geo.IsHomogeneousIdeal (totDeg σ) I →
  ∀ ω : σ → ℕ, IsFrameWeight F ω →
    (∀ v : σ → ℕ, IsFrameWeight F v → ∃ M : ℕ, ∀ m ≥ M, limit (m • ω + v) I = limit ω I) →
    Geo.IsHomogeneousIdeal (frameWt F) (limit ω I)

omit [Fintype σ] [DecidableEq σ] in
theorem neg_one_pow_card_filter (U : Finset σ) (p : σ → Prop) [DecidablePred p] :
    (-1 : ℤ) ^ (U.filter p).card = ∏ u ∈ U, if p u then -1 else 1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- **(O1) The sign rule** (the brief, (O1); the note, Corollary 1.3 (1)). For transversals `A` and
`X`, `φ(A) = (-1)^{n_L(X)} (-1)^d s(A)` with `d` the distance of `A` from `X`. With `s(A) ≥ 0`
(Theorem 1.2 (i) of `stanley_sums_note.tex`, the hypothesis `HasStanleyExpansions`) this says that
`φ(A)` has the sign `(-1)^{n_L(X)} (-1)^d`. Status: proved here (`signRule`). -/
def SignRule (F : Frame σ) : Prop :=
  ∀ (s : Finset σ →₀ ℤ) (A X : Finset σ), IsTransversal F A → IsTransversal F X →
    signedVal F s A = (-1) ^ nLower F X * (-1) ^ transDist F A X * s A

/-- **(O1)** (proved here). Over the upper coordinates `u`, `(-1)^{n_L(A)}` is the product of `-1`
for `u ∉ A` (`nLower_eq`), and `(-1)^d` the product of `-1` for the `u` in exactly one of `A`,
`X`. The factors at each `u` satisfy `[u ∉ A] = [u ∉ X] · [u in exactly one]`. -/
theorem signRule (F : Frame σ) : SignRule F := by
  intro s A X hA hX
  unfold signedVal transDist
  rw [nLower_eq F hA, nLower_eq F hX, neg_one_pow_card_filter, neg_one_pow_card_filter,
    neg_one_pow_card_filter, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun u _ => ?_
  by_cases h1 : u ∈ A <;> by_cases h2 : u ∈ X <;> simp [h1, h2]

/-- **(O2) Connected by box flips** (the brief, (O2); the note, Proposition 1.4). If `I` is prime,
then for every generic weight `ω` and every Stanley expansion `s` of its limit, the transversals
with `s(A) ≠ 0` are connected by box flips. Status: by hand, not refereed, from the theorem of
Kalkbrener and Sturmfels, *Initial complexes of prime ideals*, Adv. Math. 116 (1995), 365–376 (the
initial complex of a prime ideal for a term order is pure and strongly connected). The paper was
not opened, so its theorem number is not given. Not proved in Lean, and the cited theorem is not
stated here. Computed: all 912 chambers at `C = 2`, the 250 orbits at CASE2 and 30 random chambers
at CASE2 (the note, Section 1.4). -/
def FlipConnectedOfPrime (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) : Prop :=
  I.IsPrime → ∀ ω s, IsGeneric F I ω → IsStanleyExpansion F (limit ω I) s → FlipConnected F s

/-- **(O3) The sums at a box do not depend on the chamber** (the brief, (O3); the note,
Proposition 2.1 (1)). Let `wt` be a grading by the characters `G →₀ ℤ` of a torus `H` that
contains the scalings, a specialization of the frame grading by `φ`, for which `I` is homogeneous,
and assume (a) for `c = φ(c_frame)`. Then any two Stanley expansions `s`, `s'` of limits of generic
weights have the same `Φ^U_b` and `Φ^L_b` at every box.

The statement assumes (A2) `ClassOfExpansion F I`, the class of `I` for `wt` from a Stanley
expansion of a limit (Theorem 1.1 of the note, Theorem 1.2 (ii) of `stanley_sums_note.tex`).
`ContainsScalings` is used to make `wt` positive (`ContainsScalings.isPositiveGrading`), and the
homogeneity of `I` for `wt` then gives its homogeneity for the total degree (by hand: a component
of `wt`-degree `γ` has the total degree `v(γ)/d`). The stability of the limit under the frame torus
is part of `IsGeneric` here (`OpenChamberStable`). Status: by hand, refereed (the note,
Section 6), not proved in Lean. -/
def BoxSumsConstant (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) : Prop :=
  ClassOfExpansion F I →
  ∀ (G : Type) (wt : σ → G →₀ ℤ) (φ : (Option σ →₀ ℤ) →+ (G →₀ ℤ)),
    ContainsScalings wt → IsSpecialization F wt φ → Geo.IsHomogeneousIdeal wt I →
    SeparatesBoxes F wt (φ (Finsupp.single none 1)) →
    ∀ ω ω' s s', IsGeneric F I ω → IsGeneric F I ω' →
      IsStanleyExpansion F (limit ω I) s → IsStanleyExpansion F (limit ω' I) s' →
      ∀ b ∈ F.upper, boxSumU F s b = boxSumU F s' b ∧ boxSumL F s b = boxSumL F s' b

/-- **(O4) Duality** (the brief, (O4); the note, Proposition 2.1 (2)). In the setting of (O3),
assume also (b) (`HasDuality`) and that the number `n` of boxes is even. Then `Φ^U_b(s) = Φ^L_b(s)`
at every box, for every Stanley expansion `s` of the limit of a generic weight. With
`boxSumU_add_boxSumL` both are `σ/2`. At `C = 2` this is Proposition 4.1 of
`stanley_sums_note.tex`. `ContainsScalings` is used as in (O3) for positivity, and it gives the
canonical involution of (b), through which `δ ∈ monSymm I` implies (b)
(`hasDuality_of_mem_monSymm`). Status: by hand, refereed (the note, Section 6), not proved in
Lean. -/
def BoxSumsDual (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) : Prop :=
  ClassOfExpansion F I →
  ∀ (G : Type) (wt : σ → G →₀ ℤ) (φ : (Option σ →₀ ℤ) →+ (G →₀ ℤ)),
    ContainsScalings wt → IsSpecialization F wt φ → Geo.IsHomogeneousIdeal wt I →
    SeparatesBoxes F wt (φ (Finsupp.single none 1)) → HasDuality F wt I → Even F.upper.card →
    ∀ ω s, IsGeneric F I ω → IsStanleyExpansion F (limit ω I) s →
      ∀ b ∈ F.upper, boxSumU F s b = boxSumL F s b

/-- **(O5) The weight** (the brief, (O5); the note, Corollary 2.2). In the setting of (O4), with
`n` even, let the Stanley sum of a triple consist of the diagrams of a chamber on the `n` boxes and
`f_U + f_L` boxes with fixed hooks, `f_L` of them lower, with `2 N = n + f_U + f_L`. Then its
weight is `(f_L - f_U)/2` times the sum `ε σ` of its coefficients:
`2 · stanleyWeight = (f_L - f_U) · ε σ`. Since `ε σ = c_T` (Theorem 1.2 (iv) of
`stanley_sums_note.tex`), the weight is `c_T (f_L - f_U)/2`. The weight of the diagram of `A` is
`weight (diagOf A')` by `weight_diagOf_upperBoxes`. `ContainsScalings` is used as in (O4). Status:
by hand, refereed (the note, Section 6). Not proved in Lean. The weight 0 is false for other
frames: at `((2,1),(2,1);(3,2,1))` one frame has chambers of weights 0 and −2
(`stanley_sums_note.tex`, Computation 5.7). -/
def WeightOfSum (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) : Prop :=
  ClassOfExpansion F I →
  ∀ (G : Type) (wt : σ → G →₀ ℤ) (φ : (Option σ →₀ ℤ) →+ (G →₀ ℤ)),
    ContainsScalings wt → IsSpecialization F wt φ → Geo.IsHomogeneousIdeal wt I →
    SeparatesBoxes F wt (φ (Finsupp.single none 1)) → HasDuality F wt I → Even F.upper.card →
    ∀ fU fL N : ℕ, 2 * N = F.upper.card + fU + fL →
    ∀ ω s, IsGeneric F I ω → IsStanleyExpansion F (limit ω I) s →
      2 * stanleyWeight F fL N s = ((fL : ℤ) - fU) * (stanleySign fL N * signedSum F s)

/-! ## (O6): the action on the attracting diagrams -/

omit [Fintype σ] [DecidableEq σ] in
theorem act_apply_map (e : Equiv.Perm σ) (s : Finset σ →₀ ℤ) (A : Finset σ) :
    act e s (A.map e.toEmbedding) = s A :=
  Finsupp.mapDomain_apply (Finset.map_injective e.toEmbedding) s A

omit [Fintype σ] [DecidableEq σ] in
theorem map_symm_map (e : Equiv.Perm σ) (B : Finset σ) :
    (B.map e.symm.toEmbedding).map e.toEmbedding = B := by
  ext k
  simp [Finset.mem_map_equiv]

omit [Fintype σ] [DecidableEq σ] in
/-- `(act e s)(B) = s(e⁻¹ B)`. -/
theorem act_apply (e : Equiv.Perm σ) (s : Finset σ →₀ ℤ) (B : Finset σ) :
    act e s B = s (B.map e.symm.toEmbedding) := by
  conv_lhs => rw [← map_symm_map e B]
  exact act_apply_map e s _

/-- A permutation that commutes with `δ` maps transversals to transversals. -/
theorem isTransversal_map (F : Frame σ) (e : Equiv.Perm σ) (he : ∀ k, F.δ (e k) = e (F.δ k))
    {A : Finset σ} (hA : IsTransversal F A) : IsTransversal F (A.map e.toEmbedding) := by
  intro k
  have h : F.δ (e.symm k) = e.symm (F.δ k) := by
    apply e.injective
    rw [← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [Finset.mem_map_equiv]
  rw [← h]
  exact hA _

theorem symm_comm (F : Frame σ) (e : Equiv.Perm σ) (he : ∀ k, F.δ (e k) = e (F.δ k)) :
    ∀ k, F.δ (e.symm k) = e.symm (F.δ k) := by
  intro k
  apply e.injective
  rw [← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- An element of the geometric Weyl group of the frame commutes with `δ`. -/
theorem comm_of_mem_frameSymm {F : Frame σ} {I : Ideal (MvPolynomial σ ℂ)} {e : Equiv.Perm σ}
    (he : e ∈ frameSymm F I) : ∀ k, F.δ (e k) = e (F.δ k) := by
  have h := Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 he).2 F.δ (Set.mem_singleton _)
  intro k
  exact congrArg (fun f : Equiv.Perm σ => f k) h

/-- **The attracting diagram of `act e s` is `e(X)`** (proved here), for a permutation `e` that
commutes with `δ`: `(act e s)(e A) = s(A)`, and `e` permutes the transversals. -/
theorem isAttracting_act (F : Frame σ) (e : Equiv.Perm σ) (he : ∀ k, F.δ (e k) = e (F.δ k))
    {s : Finset σ →₀ ℤ} {X : Finset σ} (hX : IsAttracting F s X) :
    IsAttracting F (act e s) (X.map e.toEmbedding) := by
  refine ⟨isTransversal_map F e he hX.1, fun B hB hne => ?_⟩
  rw [act_apply_map, act_apply]
  refine hX.2 _ (isTransversal_map F e.symm (symm_comm F e he) hB) fun h => hne ?_
  rw [← h, map_symm_map]

/-- **A permutation that fixes `s` fixes its attracting diagram** (proved here): if `e` commutes
with `δ`, `X` is the attracting diagram of `s` and `act e s = s`, then `e(X) = X`. -/
theorem map_eq_of_act_eq (F : Frame σ) (e : Equiv.Perm σ) (he : ∀ k, F.δ (e k) = e (F.δ k))
    {s : Finset σ →₀ ℤ} {X : Finset σ} (hX : IsAttracting F s X) (hs : act e s = s) :
    X.map e.toEmbedding = X := by
  have h := isAttracting_act F e he hX
  rw [hs] at h
  exact h.unique hX

/-- **(O6) The attracting diagram is equivariant** (the brief, (O6); the note, Corollary 1.3 (2)
with Proposition 1.2). For `e` in the geometric Weyl group of the frame and a generic `ω`, if `X`
is the attracting diagram of the chamber of `ω ∘ e`, then `e(X)` is the attracting diagram of the
chamber of `ω`. Status: proved here from (A4) `ExpansionComp` (`attractingEquivariant_of`), and
unconditionally (`attractingEquivariant`), since (A4) is proved (`expansionComp_holds`,
`GenStanleySumsAction.lean`). -/
def AttractingEquivariant (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) : Prop :=
  ∀ e ∈ frameSymm F I, ∀ (ω : σ → ℕ) (X : Finset σ), IsGeneric F I ω →
    IsChamberAttracting F I (ω ∘ e) X → IsChamberAttracting F I ω (X.map e.toEmbedding)

/-- **(O6) from (A4)** (proved here). By (A4), `act e s` is a Stanley expansion of the limit of
`ω`, and its attracting diagram is `e(X)` (`isAttracting_act`). -/
theorem attractingEquivariant_of {F : Frame σ} {I : Ideal (MvPolynomial σ ℂ)}
    (hE : ExpansionComp F I) : AttractingEquivariant F I := by
  rintro e he ω X hω ⟨s, hs, hX⟩
  exact ⟨act e s, hE e he ω s hω hs, isAttracting_act F e (comm_of_mem_frameSymm he) hX⟩

/-- **The stabilizer of a chamber fixes its attracting diagram** (the brief, (C4′), the consequence
of (O6)). For `e` in the geometric Weyl group of the frame and a generic `ω` whose limit is the limit
of `ω ∘ e`, `e` fixes the attracting diagram of the chamber of `ω`. Status: proved here from (A4)
and `ExpansionUnique` (`attractingStabilizer_of`), and unconditionally (`attractingStabilizer`),
since both are proved (`expansionComp_holds`, `expansionUnique_holds`,
`GenStanleySumsAction.lean`). -/
def AttractingStabilizer (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) : Prop :=
  ∀ e ∈ frameSymm F I, ∀ (ω : σ → ℕ) (X : Finset σ), IsGeneric F I ω →
    limit (ω ∘ e) I = limit ω I → IsChamberAttracting F I ω X → X.map e.toEmbedding = X

/-- **`AttractingStabilizer` from (A4) and the uniqueness of Stanley expansions** (proved here).
If `s` is the Stanley expansion of the limit of `ω`, it is also one of the limit of `ω ∘ e`, so by
(A4) `act e s` is a Stanley expansion of the limit of `ω`, which is `s` by uniqueness. Then
`map_eq_of_act_eq`. -/
theorem attractingStabilizer_of {F : Frame σ} {I : Ideal (MvPolynomial σ ℂ)}
    (hE : ExpansionComp F I) (hU : ExpansionUnique F) : AttractingStabilizer F I := by
  rintro e he ω X hω hlim ⟨s, hs, hX⟩
  have h1 : IsStanleyExpansion F (limit ω I) (act e s) :=
    hE e he ω s hω (by rw [hlim]; exact hs)
  exact map_eq_of_act_eq F e (comm_of_mem_frameSymm he) hX (hU _ _ _ h1 hs)

/-- **(O6) holds** for every frame `F` and every ideal `I` (proved here):
`attractingEquivariant_of` with (A4) `expansionComp_holds` (`GenStanleySumsAction.lean`). -/
theorem attractingEquivariant (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) :
    AttractingEquivariant F I :=
  attractingEquivariant_of (expansionComp_holds F I)

/-- **The stabilizer of a chamber fixes its attracting diagram**, for every frame `F` and every
ideal `I` (proved here): `attractingStabilizer_of` with (A4) `expansionComp_holds` and
`expansionUnique_holds` (`GenStanleySumsAction.lean`). -/
theorem attractingStabilizer (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) :
    AttractingStabilizer F I :=
  attractingStabilizer_of (expansionComp_holds F I) (expansionUnique_holds F)

/-! ## Observed, not proved -/

/-- **Property 5 in every chamber with an attracting diagram** (the brief, "Not general"; the note,
Section 1.4): for every generic `ω` and every Stanley expansion `s` of its limit with an attracting
diagram `X`, `s` is reached by flips away from `X`. Status: observed, not proved, for a given frame
an open question. It holds in all 912 chambers at `C = 2`, in the 250 orbits at CASE2 and in the
28 random chambers at CASE2 that have an attracting diagram. For the frames of all triples it is
Conjecture A3 (`GenStanleySumsConj.lean`). -/
def ChambersReachedByFlips (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) : Prop :=
  ∀ ω s X, IsGeneric F I ω → IsStanleyExpansion F (limit ω I) s → IsAttracting F s X →
    ReachedByFlips F s X

end

end FrameSums

end UnionCorr
