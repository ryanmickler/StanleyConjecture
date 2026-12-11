import StanleyConj.GenStanleyChambers
import StanleyConj.S6StanleySums

/-!
# Observations on the Stanley sums of chambers at `C = 2`

This file states, for the triple `((2,1),(2,1);(3,2,1))` (`N = 6`, `c_T = 2`), the observations
about the Stanley sums of chambers whose general definitions are in `GenStanleySumsObs.lean`: the
shape of a Stanley expansion by the distance from its attracting diagram, the attracting diagrams
(the twelve designs), and the sign and weight of the Stanley sum. It proves the hypotheses of
(O4) at `C = 2` other than (a).

**Sources.** All are ours and unpublished, in the worktree `blissful-wu-bcf352`, directory
`stanley/hidden_structure_2/`, except the data file.
* `chamber_sums_observations_lean_brief.md` (version of 9 December 2026 with (C4′)), called the
  brief below: Part 4, and (C4′) for `C = 2`.
* `case2_stanley_sums_note.md` (version of 9 December 2026), called the note below: Sections 1.4,
  4 and 6.
* `stanley_sums_weyl_action_lean_brief.md`, Part 2 (the six types and the 912 chambers),
  formalized in `S6StanleySums.lean`: `frame2`, `c2Rep j`, `c2RepType j`, `chamberType`, `dVec`.
* `stanley_sums_note.tex` (`stanley/hidden_structure_2/`, version of 8 December 2026):
  Proposition 4.1.
* The data file `code/chamber_fan_c2.json` (committed), read through `S6StanleySumsData.lean`.

The orbits `j : Fin 6` are in the order of the table of `stanley_sums_weyl_action_lean_brief.md`,
Part 2: no edge, one edge, path with two edges, triangle, star with three edges, star with four
edges. The number of edges of the type of orbit `j` is `c2Edges j`, the number of edges of the
graph `Γ` of `c2RepType j`.

**Statements** (each a `def … : Prop`): `C2RepShape` and `C2AllShape` (Part 4),
`C2AttractingDesigns`, `C2DesignOrbit` and `C2HalfSpace` ((C4′) at `C = 2`), and `C2SignAndWeight`
(the example of the sign `ε` in (O5)). `c2Rep_attracting` proves the attracting-diagram claim
for the six stored coefficient tables. It does not identify those tables with expansions of
actual initial ideals or prove completeness.

**Proved here** (the hypotheses of (O4) at `C = 2` other than (a), for the weights `plWt` in the
characters of the maximal torus of `GL_6`): `c2ContainsScalings` (with `v` the sum of the
coordinates and `d = 3`; no integral cocharacter with `d = 1` exists), `c2Specialization`, and (b)
`c2Duality`, from `complE ∈ monSymm (Yideal 3)` through `hasDuality_of_mem_monSymm`. The
involution of (b) is `θ(x) = (Σ x/3)·(1, …, 1) - x`, with rational coefficients; its algebra map is
the complement substitution `S6.complF` of `positivity_notes.md` Proposition 14.2
(`c2_dualMap_eq`).
-/

open MvPolynomial

namespace UnionCorr

namespace FrameSums.C2

open S6

/-- The number of edges of the type of orbit `j`: `0, 1, 2, 3, 3, 4`. -/
def c2Edges (j : Fin 6) : ℕ := (c2RepType j).2.2.card

/-- **The shape of a type with `e` edges** (the brief, Part 4; the note, Section 4). The function `s`
is supported on transversals and has an attracting diagram `X` with `s(X) = 7 - e`. Every other
transversal with a nonzero value is at distance 1 from `X` with the value 2, at distance 2 with the
value 1, at distance 3 with the value 2, or at distance 4 with the value 1. There are `10 - e`,
`15`, `e` and `e` of them at the distances 1, 2, 3 and 4, so `s` has `26 + e` diagrams. Finally,
`s` is connected by box flips and reached by flips away from `X`. -/
def C2ShapeOf (s : Finset (YCoord 3) →₀ ℤ) (e : ℕ) : Prop :=
  (∀ A ∈ s.support, IsTransversal frame2 A) ∧
  ∃ X, IsAttracting frame2 s X ∧ s X = 7 - (e : ℤ) ∧
    (∀ A ∈ s.support, A ≠ X →
      (transDist frame2 A X = 1 ∧ s A = 2) ∨ (transDist frame2 A X = 2 ∧ s A = 1) ∨
      (transDist frame2 A X = 3 ∧ s A = 2) ∨ (transDist frame2 A X = 4 ∧ s A = 1)) ∧
    (s.support.filter fun A => transDist frame2 A X = 1).card = 10 - e ∧
    (s.support.filter fun A => transDist frame2 A X = 2).card = 15 ∧
    (s.support.filter fun A => transDist frame2 A X = 3).card = e ∧
    (s.support.filter fun A => transDist frame2 A X = 4).card = e ∧
    FlipConnected frame2 s ∧ ReachedByFlips frame2 s X

/-- **Part 4 for the six representatives** (the brief, Part 4): the Stanley expansion `c2Rep j` of
the representative chamber of orbit `j` has the shape of a type with `c2Edges j` edges. Status:
computed from `code/chamber_fan_c2.json` (the brief, Part 4). Not proved. -/
def C2RepShape : Prop := ∀ j, C2ShapeOf (c2Rep j) (c2Edges j)

/-- **Part 4 for all 912 chambers** (the brief, Part 4): for every generic weight `ω` and every
Stanley expansion `s` of its limit, `s` has the shape of a type with the number of edges of the
graph `Γ` of the type of `ω`. Status: computed for the six representatives (`C2RepShape`); for the
other chambers it follows from `C2StanleySums` (computed, `S6StanleySums.lean`), from the
invariance of the shape under the geometric Weyl group (by hand: an element that commutes with
`complE` permutes the boxes, so it preserves distances and box flips; `isAttracting_act` is the
part proved here), and from the invariance of the number of edges of the type. Not proved. -/
def C2AllShape : Prop :=
  ∀ ω s, IsGeneric frame2 (Yideal 3) ω → IsStanleyExpansion frame2 (limit ω (Yideal 3)) s →
    C2ShapeOf s (chamberType ω).2.2.card

/-- **The transversal of the design of `ε d_i`**: the coordinates `m` with `ε d_i(m) = -1`. The
coordinates outside it, which do not vanish on its subspace, are the ten 3-subsets of the
2-(6,3,2) design with the vector `ε d_i`. -/
def designX (i : Fin 6) (ε : Bool) : Finset (YCoord 3) :=
  Finset.univ.filter fun m => (if ε then 1 else -1) * dVec i m = -1

private def repX (j : Fin 6) : Finset (YCoord 3) :=
  designX (c2RepType j).1 (c2RepType j).2.1

private def repRows (j : Fin 6) : List (Finset (YCoord 3) × ℤ) :=
  (c2RepList.getD j []).map fun p => (p.1.toFinset, p.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem repRows_checked (j : Fin 6) :
    ((repRows j).map Prod.fst).Nodup ∧
    ((repRows j).all fun p => decide
      (IsTransversal frame2 p.1 ∧ (p.1 = repX j ∨ p.2 < 7 - (c2Edges j : ℤ)))) = true ∧
    (repRows j).find? (fun p => p.1 == repX j) = some (repX j, 7 - (c2Edges j : ℤ)) := by
  fin_cases j <;> decide

private theorem c2Rep_apply (j : Fin 6) (A : Finset (YCoord 3)) :
    c2Rep j A = (((repRows j).find? fun p => p.1 == A).map Prod.snd).getD 0 := by
  have aux (l : List (Finset (YCoord 3) × ℤ)) (hl : (l.map Prod.fst).Nodup) :
      ((l.map fun p => Finsupp.single p.1 p.2).sum : Finset (YCoord 3) →₀ ℤ) A =
        ((l.find? fun p => p.1 == A).map Prod.snd).getD 0 := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨hp, hl⟩ := List.nodup_cons.mp hl
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply,
        List.find?_cons]
      by_cases he : p.1 = A
      · have hnone : (l.find? fun q => q.1 == A) = none := by
          apply List.find?_eq_none.mpr
          intro q hq hh
          have hqA : q.1 = A := beq_iff_eq.mp hh
          exact hp (List.mem_map.mpr ⟨q, hq, hqA.trans he.symm⟩)
        simp [he, ih hl, hnone]
      · have hb : (p.1 == A) = false := by
          cases hb' : (p.1 == A)
          · rfl
          · exact (he (beq_iff_eq.mp hb')).elim
        simp [he, ih hl, hb]
  have h := aux (repRows j) (repRows_checked j).1
  rw [repRows, List.map_map] at h
  exact h

/-- The six stored coefficient tables have the indicated design as unique maximizer.
This is a finite check of the tables, independent of their geometric realization. -/
theorem c2Rep_attracting (j : Fin 6) :
    IsAttracting frame2 (c2Rep j) (designX (c2RepType j).1 (c2RepType j).2.1) ∧
      c2Rep j (designX (c2RepType j).1 (c2RepType j).2.1) = 7 - (c2Edges j : ℤ) := by
  change IsAttracting frame2 (c2Rep j) (repX j) ∧ c2Rep j (repX j) = _
  obtain ⟨_, hall, hx⟩ := repRows_checked j
  have props (p) (hp : p ∈ repRows j) :
      IsTransversal frame2 p.1 ∧ (p.1 = repX j ∨ p.2 < 7 - (c2Edges j : ℤ)) :=
    of_decide_eq_true (List.all_eq_true.mp hall p hp)
  have hX : c2Rep j (repX j) = 7 - (c2Edges j : ℤ) := by
    rw [c2Rep_apply, hx]
    rfl
  refine ⟨⟨(props _ (List.mem_of_find?_eq_some hx)).1, fun A _ hne => ?_⟩, hX⟩
  rw [hX, c2Rep_apply]
  cases hf : (repRows j).find? (fun p => p.1 == A) with
  | none =>
    have hEdges : c2Edges j ≤ 4 := by fin_cases j <;> decide
    simp only [Option.map_none, Option.getD_none]
    omega
  | some p =>
    have hp := props p (List.mem_of_find?_eq_some hf)
    have hb : (p.1 == A) = true :=
      List.find?_some (p := fun q : Finset (YCoord 3) × ℤ => q.1 == A) hf
    have he : p.1 = A := beq_iff_eq.mp hb
    exact hp.2.resolve_left (fun h => hne (he.symm.trans h))

/-- If a stored table is realized in a chamber, the corresponding design and its
translates are the attracting diagrams throughout that chamber orbit. -/
theorem c2Rep_attracting_on_orbit (j : Fin 6) (τ : Chamber frame2 (Yideal 3))
    (hs : IsStanleyExpansion frame2 τ.ideal (c2Rep j))
    (e : frameSymm frame2 (Yideal 3)) :
    ∃ s, IsStanleyExpansion frame2 (e • τ).ideal s ∧
      IsAttracting frame2 s ((designX (c2RepType j).1 (c2RepType j).2.1).map
        e.val.toEmbedding) :=
  ⟨act e.val (c2Rep j), τ.expansion_smul e hs,
    isAttracting_act frame2 e.val (comm_of_mem_frameSymm e.property) (c2Rep_attracting j).1⟩

/-- **The attracting diagrams at `C = 2` are the designs** (the brief, (C4′) and
`stanley_sums_weyl_action_lean_brief.md`, Part 2, item 4; the note, Section 4): for every generic
weight `ω` of type `(i, ε, Γ)` and every Stanley expansion `s` of its limit, the attracting diagram
of `s` is `designX i ε`. Status: computed. Not proved. -/
def C2AttractingDesigns : Prop :=
  ∀ ω s, IsGeneric frame2 (Yideal 3) ω → IsStanleyExpansion frame2 (limit ω (Yideal 3)) s →
    IsAttracting frame2 s (designX (chamberType ω).1 (chamberType ω).2.1)

/-- **The twelve designs form one orbit** (the brief, (C4′); the note, Section 1.4): the twelve
transversals `designX i ε` are pairwise different, `geomWeylGroup` permutes them transitively,
and the stabilizer of each in `geomWeylGroup` (of order 1440) has order 120. Status: computed
(`code/positivity_chamber_shape.py`, part (5)). Not proved. -/
def C2DesignOrbit : Prop :=
  (∀ i ε i' ε', designX i ε = designX i' ε' → i = i' ∧ ε = ε') ∧
  (∀ i ε i' ε', ∃ e ∈ geomWeylGroup, (designX i ε).map e.toEmbedding = designX i' ε') ∧
  ∀ i ε, Nat.card {e : Equiv.Perm (YCoord 3) // e ∈ geomWeylGroup ∧
    (designX i ε).map e.toEmbedding = designX i ε} = 120

/-- The character `c = Σ_k e_k` of the torus of `GL_6`, the sum of the weights `plWt m` and
`plWt (complE m)` of the two coordinates of a box. -/
noncomputable def c2C : Fin 6 →₀ ℤ := ∑ k : Fin 6, Finsupp.single k 1

/-- The weights of the two coordinates of a box have the sum `c2C` (proved here, from
`S6.plWt_complE`). -/
theorem plWt_add_complE (m : YCoord 3) : plWt m + plWt (complE m) = c2C := by
  rw [plWt_complE]
  show plWt m + (one6 - plWt m) = one6
  abel

/-- **The torus of `GL_6` contains the scalings** (proved here): the sum `v` of the coordinates is
`3` on every weight `plWt m`, so `d = 3`. An integral `v` with `v(plWt m) = 1` for all `m` does not
exist, since it would give `v(e_i) = 1/3`. -/
theorem c2ContainsScalings : ContainsScalings plWt :=
  ⟨sumHom, 3, by norm_num, sumHom_plWt⟩

/-- **`plWt` is a specialization of the frame grading** (proved here), by `specMap plWt c2C`. -/
theorem c2Specialization : IsSpecialization frame2 plWt (specMap plWt c2C) :=
  isSpecialization_specMap frame2 plWt c2C plWt_add_complE

/-- **Hypothesis (b) at `C = 2`** (proved here): `complE ∈ monSymm (Yideal 3)` (`monSymm_Yideal`,
`complE_mem`), so `hasDuality_of_mem_monSymm` gives (b) with the rational involution
`θ(x) = (Σ x/3)·c2C - x`. -/
theorem c2Duality : HasDuality frame2 plWt (Yideal 3) := by
  refine hasDuality_of_mem_monSymm frame2 plWt (specMap plWt c2C) (Yideal 3) c2ContainsScalings
    c2Specialization ?_
  show complE ∈ MonSymm.monSymm (Yideal 3)
  rw [monSymm_Yideal]
  exact complE_mem

/-- **The involution of (b) at `C = 2` is the complement substitution** (proved here):
`dualMap sumHom 3 c2C` is `S6.complF`, `x̂_k ↦ (1/3) Σ_l x̂_l - x̂_k` (`positivity_notes.md`
Proposition 14.2, `S6.ComplementInvariance`). -/
theorem c2_dualMap_eq : dualMap sumHom 3 c2C = complF := by
  apply MvPolynomial.algHom_ext
  intro k
  have h1 : complF (X k) = C (1 / 3 : ℚ) * (∑ l : Fin 6, X l) - X k := by simp [complF]
  rw [dualMap_X, h1, sumHom_single]
  show C (((1 : ℤ) : ℚ) / ((3 : ℤ) : ℚ)) * Geo.lin one6 - X k = _
  rw [lin_one6]
  norm_num

/-- **No attracting set** (the brief, (C4′)): for every design, no one-parameter subgroup of the
torus of `GL_6` with `Σ_k v_k = 0` is positive on the weights `plWt m` of the ten coordinates
outside `designX i ε`. So the attracting diagram is not the attracting set of a one-parameter
subgroup of that torus. Status: computed (`code/positivity_attracting_diagram_halfspace.py`, for
the six representatives; the other designs follow by `C2DesignOrbit` and the invariance of the
property, by hand). Not proved. -/
def C2HalfSpace : Prop := ∀ i ε, NoPositiveCocharacter plWt c2C (designX i ε)

/-- **The sign `ε` and the weight at `C = 2`** (the note, Section 6; the statement (O5) of
`GenStanleySumsObs.lean`): with `f_U = f_L = 1` and `N = 6`, the sign is `ε = (-1)^{1 - 6} = -1`,
each of the six representatives has `σ = -2`, so the Stanley coefficients have the sum
`ε σ = 2 = c_T`, and the weight of the Stanley sum is 0 (`stanley_sums_note.tex`, Proposition 4.1).
Status: `ε = -1` and `σ = -2` are the example of the note. `σ = -2` and the weight 0 for these six
expansions with `f_L = 1`, `N = 6` were recomputed from `code/chamber_fan_c2.json` in a scratch
check on 9 December 2026. The hooks of the two boxes with fixed hooks were not checked.
Not proved. -/
def C2SignAndWeight : Prop :=
  ∀ j, signedSum frame2 (c2Rep j) = -2 ∧ stanleySign 1 6 = -1 ∧
    stanleyWeight frame2 1 6 (c2Rep j) = 0

end FrameSums.C2

end UnionCorr
