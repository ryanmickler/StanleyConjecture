import StanleyConj.GenStanleySums
import StanleyConj.S6StanleySumsData
import StanleyConj.S6MonSymmGen

/-!
# The Stanley sums of the Plücker frame at `C = 2`

This file states the classification of the Stanley sums of the cone `Yideal 3` over `Gr(3,6)` for
the Plücker frame at `C = 2`: the generic weights, the chambers, the six orbits of Stanley sums and
their number 912, and the limit of the chamber without an edge. The frame, its geometric Weyl group
(`FrameSymmC2`) and the data checks are proved. The classification is computed and stated as `Prop`s.

**Sources.** Both are ours and unpublished.
* `stanley_sums_weyl_action_lean_brief.md` (an uncommitted file in the worktree `blissful-wu-bcf352`,
  version of 9 December 2026), called the brief below: Part 2 ("The theorem (computed, not
  proved)", items 1–6).
* `stanley_sums_note.tex` (`stanley/hidden_structure_2/`): Section `sec:example` (l. 432),
  Proposition `prop:baby` (l. 450) and Computation `comp:baby` (l. 492).

Here `σ = YCoord 3`, `I = Yideal 3` (the cone over `Gr(3,6)`), `δ = complE` (the complement of
3-subsets) and `upper = c2Upper`, the coordinates `u_b` of key `upper` of `chamber_fan_c2.json`.
The data are generated (`S6StanleySumsData.lean`, by `tools/gen_c2_stanley_data.py`).

**Data and definitions.**
* `frame2`: the frame, whose axioms are checked by `decide`.
* `dVec`: the six vectors `d_1, …, d_6` of the 2-(6,3,2) designs, and `xc ω i = Σ_m d_i(m) ω_m`.
* `GenericCrit`, `chamberType`: the criterion of item 1 and the type `(i, ε, Γ)` of item 2.
* `c2Rep j`, `c2RepType j`: the Stanley expansion and the type of a representative chamber of the
  orbit `j` (the order of the table of the brief: no edge, one edge, path with two edges, triangle,
  star with three edges, star with four edges). `t0 = c2RepType 0` is the type of the chamber
  without an edge, `(2, false, ∅)`.
* `c2Limit0Gen k` (`k < 52`): the generators of the limit of that chamber, the initial forms of the
  data file transported from the Plücker coordinates by `p_S = eps m · z m` (`plSet m = S`).
* `c2Weight0`: a weight in that chamber (`weight20` of the data file plus `96`).

**Statements.**
* Proved here: `frameSymmC2` (the geometric Weyl group of the frame is `geomWeylGroup`), `c2NoDisjoint`
  (item 2: `Γ` has no two disjoint edges), `c2Weight0_frameWeight`, `c2Weight0_crit`,
  `chamberType_c2Weight0` (the weight `c2Weight0` is a frame weight of type `t0` that satisfies the
  criterion), and the checks `c2CoordList_plSet` and `c2Limit0Terms_frameHomogeneous` of the data.
* Computed, not proved (`def … : Prop`): `C2Generic` (item 1), `C2Chambers` (item 3),
  `C2StanleySums` (items 4–5), `C2OrbitSizes` (item 5), `C2Card` (items 3–4), `C2Chamber0` (the
  limit and the Stanley expansion of the chamber without an edge).
-/

open MvPolynomial

namespace UnionCorr

namespace FrameSums.C2

open S6

/-! ## The data -/

/-- **The coordinates of the data file** (checked here): entry `k` of `c2CoordList` has the
3-subset `plSet` equal to the `k`-th 3-subset of `{0, …, 5}` in lexicographic order. -/
theorem c2CoordList_plSet : c2CoordList.map plSet = c2SubsetList := by
  decide

/-- The index of a coordinate in the data file. -/
def c2Idx (m : YCoord 3) : ℕ := c2CoordList.idxOf m

/-- **The coordinates `u_b` of the ten boxes** (key `upper` of `chamber_fan_c2.json`). -/
def c2Upper : Finset (YCoord 3) := c2UpperList.toFinset

theorem complE_complE (k : YCoord 3) : complE (complE k) = k := by
  rcases k with _ | (⟨i, j⟩ | ⟨j, i⟩ | _) <;> rfl

theorem complE_ne_self : ∀ k : YCoord 3, complE k ≠ k := by
  decide

/-- Each box has exactly one coordinate in `c2Upper` (checked here). -/
theorem mem_c2Upper : ∀ k : YCoord 3, k ∈ c2Upper ↔ complE k ∉ c2Upper := by
  decide

/-- **The frame at `C = 2`**: `δ = complE` and `upper = c2Upper`. -/
def frame2 : Frame (YCoord 3) := ⟨complE, complE_complE, complE_ne_self, c2Upper, mem_c2Upper⟩

/-- **The vectors `d_1, …, d_6`** of six of the twelve 2-(6,3,2) designs (key `d_vectors`): `d_i`
is `+1` on the ten 3-subsets of the design and `-1` on the others. -/
def dVec (i : Fin 6) (m : YCoord 3) : ℤ := (c2DList.getD i []).getD (c2Idx m) 0

/-- The six vectors sum to `0` at every coordinate (checked here). -/
theorem dVec_sum : ∀ m : YCoord 3, ∑ i : Fin 6, dVec i m = 0 := by
  decide

/-- **The coordinates `x_i(ω) = Σ_m d_i(m) ω_m`** on the frame weights (the brief, Part 2). -/
def xc (ω : YCoord 3 → ℕ) (i : Fin 6) : ℤ := ∑ m, dVec i m * ω m

theorem xc_sum (ω : YCoord 3 → ℕ) : ∑ i, xc ω i = 0 := by
  unfold xc
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← Finset.sum_mul, dVec_sum, zero_mul]

/-- **Item 1, the criterion**: `x_a + x_b ≠ 0` for all `a ≠ b`, and the largest `|x_i|` is attained
at one index. -/
def GenericCrit (ω : YCoord 3 → ℕ) : Prop :=
  (∀ a b, a ≠ b → xc ω a + xc ω b ≠ 0) ∧ ∃ i, ∀ j, j ≠ i → |xc ω j| < |xc ω i|

/-- The graph `Γ` of a vector `x` for the index `i` and the sign `ε`: the pairs `{a, b}` of two
different indices other than `i` with `ε (x_a + x_b) > 0`. -/
def gammaOf (x : Fin 6 → ℤ) (i : Fin 6) (ε : Bool) : Finset (Sym2 (Fin 6)) :=
  Finset.univ.filter fun p : Sym2 (Fin 6) => ¬ p.IsDiag ∧ i ∉ p ∧
    Sym2.lift ⟨fun a b => decide ((if ε then 1 else -1) * (x a + x b) > 0),
      fun a b => by simp [add_comm]⟩ p = true

open Classical in
/-- **Item 2, the type `(i, ε, Γ)` of a weight**: `i` the index of the largest `|x_i|`,
`ε = (x_i > 0)`, and `Γ = gammaOf x i ε`. The value is `(0, false, ∅)` when the largest `|x_i|` is
not attained at one index. -/
noncomputable def chamberType (ω : YCoord 3 → ℕ) : Fin 6 × Bool × Finset (Sym2 (Fin 6)) :=
  if h : ∃ i, ∀ j, j ≠ i → |xc ω j| < |xc ω i| then
    (Classical.choose h, decide (0 < xc ω (Classical.choose h)),
      gammaOf (xc ω) (Classical.choose h) (decide (0 < xc ω (Classical.choose h))))
  else (0, false, ∅)

/-- The type of the representative chamber of the orbit `j` (key `type` of the data file). -/
def c2RepType (j : Fin 6) : Fin 6 × Bool × Finset (Sym2 (Fin 6)) :=
  match c2RepTypeList.getD j (0, false, []) with
  | (i, ε, g) => (i, ε, (g.map fun p => s(p.1, p.2)).toFinset)

/-- **The type of the chamber without an edge**: `(2, false, ∅)` (`x_3` has the largest absolute
value, it is negative, and `Γ` is empty). -/
def t0 : Fin 6 × Bool × Finset (Sym2 (Fin 6)) := c2RepType 0

theorem t0_eq : t0 = (2, false, ∅) := by
  decide

/-- The function on the sets of coordinates with the values of a list of pairs `(A, n)`. -/
noncomputable def finsuppOfList (l : List (List (YCoord 3) × ℤ)) : Finset (YCoord 3) →₀ ℤ :=
  (l.map fun p => Finsupp.single p.1.toFinset p.2).sum

/-- **The Stanley expansion of the representative chamber of the orbit `j`** (key `cycle` of the
data file): each transversal is given by its ten vanishing coordinates. `c2Rep 0` (the chamber
without an edge) has the value `7` at one transversal `X`, `2` at the ten transversals that differ
from `X` in one box, and `1` at fifteen transversals that differ from `X` in two boxes (checked by
the generator).

The transversal `X` is the **attracting diagram** of the chamber: the diagram of the largest
multiplicity in its Stanley sum, when there is exactly one such diagram. The other diagrams are
box flips of `X`, and the distance of a diagram from `X` is the number of box flips. That one
diagram has the largest multiplicity is observed, not proved: it holds for the six types of
chambers at `C = 2` and for the 250 orbits found at CASE2. The name does not refer to the
attracting set of the weight of the chamber: the subspace on which the coordinate of smaller
weight vanishes in every box is `X` in 2 of the 6 types at `C = 2` and in 136 of the 250 orbits at
CASE2, and differs from `X` in one to three boxes otherwise. -/
noncomputable def c2Rep (j : Fin 6) : Finset (YCoord 3) →₀ ℤ := finsuppOfList (c2RepList.getD j [])

/-- **A weight in the chamber without an edge**: `weight20` of orbit 5 of the data file plus `96`. -/
def c2Weight0 (m : YCoord 3) : ℕ := c2Weight0List.getD (c2Idx m) 0

/-- The term `c · p_{m₁} ⋯ p_{m_d}` transported by `p_S = eps m · z m`: the polynomial
`c · ∏_i (eps m_i · X m_i)`. -/
noncomputable def plTerm (t : ℤ × List (YCoord 3)) : MvPolynomial (YCoord 3) ℂ :=
  (t.1 : ℂ) • (t.2.map fun m => C (eps m) * X m).prod

/-- **The 52 generators of the limit of the chamber without an edge**, in the coordinates `z` of
`Yideal 3`: the initial forms of the data file (key `groebner_basis` of orbit 5, the terms of lowest
degree for `weight20`), with the Plücker coordinate `p_S` replaced by `eps m · z m`, `plSet m = S`
(`eps` of `S6Wedge.lean`, the signs with which `Yideal 3` is the cone of decomposable vectors). The
generator checked at random points of `Yset 3` that the transported elements of the Gröbner basis
vanish there. -/
noncomputable def c2Limit0Gen (k : Fin 52) : MvPolynomial (YCoord 3) ℂ :=
  ((c2Limit0Terms.getD k []).map plTerm).sum

/-- The weight of a monomial (a list of coordinates with repetition) for the frame grading, as the
exponent of `c` and the list of the exponents of `t_u` for `u` in `c2UpperList`. -/
def frameWtVec (ms : List (YCoord 3)) : ℤ × List ℤ :=
  ((ms.filter fun m => m ∉ c2UpperList).length,
    c2UpperList.map fun u => (ms.count u : ℤ) - ms.count (complE u))

/-- **Every generator is homogeneous for the frame grading** (checked here on the term lists): all
terms of each generator have the same weight `frameWtVec`. The transport `p_S = eps m · z m`
changes only the coefficients, so this is the homogeneity of `c2Limit0Gen k` for `frameWt frame2`
at the level of the terms. -/
theorem c2Limit0Terms_frameHomogeneous :
    c2Limit0Terms.all (fun g => g.all fun t => frameWtVec t.2 = frameWtVec (g.headD (0, [])).2) =
      true := by
  decide

/-! ## Statements -/

/-- **Item 1, the generic weights** (the brief, Part 2, item 1): a frame weight is generic for
`Yideal 3` exactly when it satisfies `GenericCrit`. Status: computed (`positivity_chamber_fan_c2.py`),
not proved. -/
def C2Generic : Prop :=
  ∀ ω, IsFrameWeight frame2 ω → (IsGeneric frame2 (Yideal 3) ω ↔ GenericCrit ω)

/-- **Item 2, `Γ` has no two disjoint edges** (the brief, Part 2, item 2, by hand): for a weight that
satisfies the criterion, two different edges of `Γ` have a common index. -/
def C2NoDisjoint : Prop :=
  ∀ ω, GenericCrit ω → ∀ p ∈ (chamberType ω).2.2, ∀ q ∈ (chamberType ω).2.2,
    p ≠ q → ∃ a, a ∈ p ∧ a ∈ q

/-- **Item 3, the chambers** (the brief, Part 2, item 3): two generic weights have the same limit
exactly when they have the same type. Status: computed, not proved. -/
def C2Chambers : Prop :=
  ∀ ω ω', IsGeneric frame2 (Yideal 3) ω → IsGeneric frame2 (Yideal 3) ω' →
    (limit ω (Yideal 3) = limit ω' (Yideal 3) ↔ chamberType ω = chamberType ω')

/-- **Items 4–5, the set of Stanley sums** (the brief, Part 2, items 4, 5): it is the union of the
six orbits of the representatives `c2Rep j` under `geomWeylGroup`. Status: computed, not proved. -/
def C2StanleySums : Prop :=
  stanleySums frame2 (Yideal 3) = ⋃ j, {s | ∃ e ∈ geomWeylGroup, s = act e (c2Rep j)}

/-- **Item 5, the sizes of the orbits** (the brief, Part 2, item 5, table): `12, 120, 360, 120, 240,
60`. Status: computed, not proved. -/
def C2OrbitSizes : Prop :=
  ∀ j, Set.ncard {s | ∃ e ∈ geomWeylGroup, s = act e (c2Rep j)} = ![12, 120, 360, 120, 240, 60] j

/-- **Items 3–4, the number of Stanley sums**: `912`. Status: computed, not proved. -/
def C2Card : Prop := (stanleySums frame2 (Yideal 3)).ncard = 912

/-- The ideal generated by the 52 generators `c2Limit0Gen`. -/
noncomputable def c2Limit0 : Ideal (MvPolynomial (YCoord 3) ℂ) := Ideal.span (Set.range c2Limit0Gen)

/-- **The chamber without an edge** (the brief, Part 2: "A first Lean target could be one chamber").
For every frame weight `ω` that satisfies the criterion and has the type `t0`, the limit of
`Yideal 3` is the ideal `c2Limit0` of the 52 generators, and `c2Rep 0` is its Stanley expansion.
Status: computed, not proved. The script that wrote the data checked that the initial forms of the
Gröbner basis have the Hilbert series of the Plücker ideal, and it computed the values of `c2Rep 0`
as lengths at general points of the subspaces. A proof needs a certificate that writes each element
of the Gröbner basis through the Plücker relations, and the Buchberger criterion or the Hilbert
function. -/
def C2Chamber0 : Prop :=
  ∀ ω, IsFrameWeight frame2 ω → GenericCrit ω → chamberType ω = t0 →
    limit ω (Yideal 3) = c2Limit0 ∧ IsStanleyExpansion frame2 c2Limit0 (c2Rep 0)

/-- **The geometric Weyl group of the frame at `C = 2` is `geomWeylGroup`**: the monomial symmetries
of `Yideal 3` that commute with `complE`. -/
def FrameSymmC2 : Prop := frameSymm frame2 (Yideal 3) = geomWeylGroup

/-! ## Proofs -/

/-- **`FrameSymmC2`** (proved here): `monSymm (Yideal 3) = geomWeylGroup` (`monSymm_Yideal`), and
every generator of `geomWeylGroup` commutes with `complE` (`complE_mul_permE`). -/
theorem frameSymmC2 : FrameSymmC2 := by
  unfold FrameSymmC2 frameSymm
  rw [monSymm_Yideal]
  refine inf_eq_left.2 ?_
  show geomWeylGroup ≤ Subgroup.centralizer {complE}
  rw [geomWeylGroup, Subgroup.closure_le]
  rintro x (⟨τ, rfl⟩ | hx)
  · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    exact complE_mul_permE τ
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    rfl

theorem mem_gammaOf {x : Fin 6 → ℤ} {i : Fin 6} {ε : Bool} {a b : Fin 6} :
    s(a, b) ∈ gammaOf x i ε ↔ a ≠ b ∧ i ≠ a ∧ i ≠ b ∧ (if ε then 1 else -1) * (x a + x b) > 0 := by
  simp only [gammaOf, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff,
    Sym2.mem_iff, not_or, Sym2.lift_mk, decide_eq_true_eq]
  tauto

/-- **Item 2** (proved here, the argument of the brief): two disjoint edges `{a, b}`, `{c, d}` of `Γ`
and the sixth index `e` give `ε x_e = -|x_i| - ε (x_a + x_b) - ε (x_c + x_d) < -|x_i|`, because the
six coordinates sum to `0`. This contradicts `|x_e| < |x_i|`. -/
theorem c2NoDisjoint : C2NoDisjoint := by
  rintro ω ⟨-, hex⟩ p hp q hq hpq
  by_contra hdisj
  unfold chamberType at hp hq
  rw [dif_pos hex] at hp hq
  dsimp only at hp hq
  have hi := Classical.choose_spec hex
  set i := Classical.choose hex
  set x := xc ω
  set ε := decide (0 < x i)
  induction p using Sym2.ind with
  | h a b =>
  induction q using Sym2.ind with
  | h c d =>
  obtain ⟨hab, hia, hib, h1⟩ := mem_gammaOf.1 hp
  obtain ⟨hcd, hic, hid, h2⟩ := mem_gammaOf.1 hq
  have hac : a ≠ c := fun h => hdisj ⟨a, Sym2.mem_mk_left a b, by rw [h]; exact Sym2.mem_mk_left c d⟩
  have had : a ≠ d := fun h => hdisj ⟨a, Sym2.mem_mk_left a b, by rw [h]; exact Sym2.mem_mk_right c d⟩
  have hbc : b ≠ c := fun h => hdisj ⟨b, Sym2.mem_mk_right a b, by rw [h]; exact Sym2.mem_mk_left c d⟩
  have hbd : b ≠ d := fun h => hdisj ⟨b, Sym2.mem_mk_right a b, by rw [h]; exact Sym2.mem_mk_right c d⟩
  set S : Finset (Fin 6) := {i, a, b, c, d}
  have hS : S.card = 5 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem (by simp [hia, hib, hic, hid]),
      Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
  have hc : Sᶜ.card = 1 := by
    rw [Finset.card_compl, hS]
    rfl
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 hc
  have heS : e ∉ S := by
    rw [← Finset.mem_compl, he]
    exact Finset.mem_singleton_self e
  have hei : e ≠ i := fun h => heS (by rw [h]; simp [S])
  have hsum := Finset.sum_add_sum_compl S x
  rw [he, Finset.sum_singleton, xc_sum] at hsum
  have hSsum : ∑ j ∈ S, x j = x i + (x a + (x b + (x c + x d))) := by
    simp only [S]
    rw [Finset.sum_insert (by simp [hia, hib, hic, hid]), Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton]
  rw [hSsum] at hsum
  have hlt := hi e hei
  by_cases hpos : 0 < x i
  · have hε : ε = true := decide_eq_true hpos
    rw [hε] at h1 h2
    simp only [if_true, one_mul] at h1 h2
    rw [abs_of_pos hpos] at hlt
    have := neg_abs_le (x e)
    linarith
  · have hε : ε = false := decide_eq_false hpos
    rw [hε] at h1 h2
    simp only [Bool.false_eq_true, if_false, neg_one_mul] at h1 h2
    have hne : x i ≠ 0 := by
      intro h0
      have := abs_nonneg (x e)
      rw [h0, abs_zero] at hlt
      linarith
    have hneg : x i < 0 := lt_of_le_of_ne (not_lt.1 hpos) hne
    rw [abs_of_neg hneg] at hlt
    have := le_abs_self (x e)
    linarith

/-! ## The weight `c2Weight0` -/

/-- The coordinates `x_i` of `c2Weight0` are `384, 12, -1176, 12, 384, 384` (checked here). -/
theorem xc_c2Weight0 : ∀ i, xc c2Weight0 i = ![384, 12, -1176, 12, 384, 384] i := by
  decide

/-- `c2Weight0` is a frame weight: the two coordinates of every box have the sum `192`. -/
theorem c2Weight0_frameWeight : IsFrameWeight frame2 c2Weight0 :=
  ⟨192, by decide⟩

theorem c2Weight0_max : ∀ j, j ≠ 2 → |xc c2Weight0 j| < |xc c2Weight0 2| := by
  intro j
  rw [xc_c2Weight0, xc_c2Weight0]
  revert j
  decide

/-- `c2Weight0` satisfies the criterion of item 1. -/
theorem c2Weight0_crit : GenericCrit c2Weight0 := by
  refine ⟨fun a b => ?_, 2, c2Weight0_max⟩
  rw [xc_c2Weight0, xc_c2Weight0]
  revert a b
  decide

/-- A strict maximum of `|x|` is the index chosen by `chamberType`. -/
theorem choose_eq_of_max {x : Fin 6 → ℤ} (h : ∃ i, ∀ j, j ≠ i → |x j| < |x i|) (i : Fin 6)
    (hi : ∀ j, j ≠ i → |x j| < |x i|) : Classical.choose h = i := by
  by_contra hne
  exact lt_asymm (hi _ hne) (Classical.choose_spec h i (Ne.symm hne))

/-- **`c2Weight0` has the type `t0`** of the chamber without an edge. -/
theorem chamberType_c2Weight0 : chamberType c2Weight0 = t0 := by
  have hex : ∃ i, ∀ j, j ≠ i → |xc c2Weight0 j| < |xc c2Weight0 i| := ⟨2, c2Weight0_max⟩
  unfold chamberType
  rw [dif_pos hex, choose_eq_of_max hex 2 c2Weight0_max, t0_eq]
  have hx : xc c2Weight0 = ![384, 12, -1176, 12, 384, 384] := funext xc_c2Weight0
  rw [hx]
  decide

end FrameSums.C2

end UnionCorr
