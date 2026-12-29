import StanleyConj.HiveRigidity

/-!
# Gentle loops, scaling and Fulton's conjecture

This module proves that stretching three partitions by the same factor preserves
Littlewood–Richardson multiplicity one. The proof has three parts:

1. **KTW Theorem 7 (`Hive.Puzzle.no_gentle_loop_of_rigid`):**
   Every puzzle `P` with a gentle loop is non-rigid (`∃ Q : Puzzle n I J K, Q ≠ P`).
   Following Allen Knutson, Terence Tao, and Christopher Woodward,
   *The honeycomb model of `GL_n(ℂ)` tensor products II: Puzzles determine facets of the
   Littlewood–Richardson cone*, `arXiv:math/0107011v2` (§4.2, Lemmas 6–7 and Theorem 7, pp. 18–21),
   we extract a minimal-length gentle cycle `γ`, prove that `γ` is simple and chordless
   (by a finite check over the 29 valid 6-edge puzzle stars), and breathe `γ` along its normal
   lines to produce a puzzle `P' ≠ P` with the same boundary.

   Combined with `Hive.Puzzle.rigid_of_no_gentle_loop` (KTW Theorem 6, in
   `StanleyConj/HiveRigidity.lean`), this establishes the full rigidity characterization:
   `Hive.Puzzle.isRigid_iff_no_gentle_loop`.

2. **Scaling invariance of absence of gentle loops (`Hive.no_gentle_loop_scale`):**
   For a convex hive `g : ConvexHive k α β γ` and `p ≥ 1`, scaling `g` to `p • g` corresponds
   to KTW's dual `p`-inflation on `P = puzzleOfConvexHive g` (`arXiv:math/0107011v2`, §5 Lemma 8
   and §6.1, p. 26). Every vertex `(q, r')` of `P_p = puzzleOfConvexHive (p • g)` with
   `¬ (p ∣ r'.1 ∧ p ∣ r'.2)` can only lie on a straight `.zero`-edge of `P_p`, while at every
   multiple-of-`p` vertex `q + p • r`, the 6-edge star of `P_p` coincides with that of `P` at
   `q + r`. Thus any gentle loop in `P_p` projects to a gentle loop in `P`.

3. **Fulton's conjecture (`Hive.lrCoeff_stretch_eq_one`):**
   If `lrCoeff μ ν lam = 1` and `0 < p`, then stretching every row length by `p` preserves
   multiplicity one: `lrCoeff μ' ν' lam' = 1` (KTW §6.1, p. 26).
-/

open scoped BigOperators
open Finset TriGrid

namespace Hive

/-! ### 1. The 29 valid 6-edge puzzle stars and local gentle-loop lemmas -/

/-- The complete list of all 29 locally valid 6-edge label stars around an interior vertex
of a KTW puzzle. -/
def validStar (idx : Fin 29) : ZMod 6 → PuzzleLabel :=
  match idx.val with
  | 0  => ![.zero, .zero, .zero, .zero, .zero, .zero]
  | 1  => ![.zero, .zero, .zero, .zero, .ten,  .one]
  | 2  => ![.zero, .zero, .zero, .ten,  .one,  .zero]
  | 3  => ![.zero, .zero, .zero, .ten,  .one,  .one]
  | 4  => ![.zero, .zero, .ten,  .one,  .zero, .zero]
  | 5  => ![.zero, .zero, .ten,  .one,  .one,  .zero]
  | 6  => ![.zero, .zero, .ten,  .one,  .one,  .one]
  | 7  => ![.zero, .ten,  .one,  .zero, .zero, .zero]
  | 8  => ![.zero, .ten,  .one,  .zero, .ten,  .one]
  | 9  => ![.zero, .ten,  .one,  .one,  .zero, .zero]
  | 10 => ![.zero, .ten,  .one,  .one,  .one,  .zero]
  | 11 => ![.zero, .ten,  .one,  .one,  .one,  .one]
  | 12 => ![.one,  .zero, .zero, .zero, .zero, .ten]
  | 13 => ![.one,  .zero, .zero, .zero, .ten,  .one]
  | 14 => ![.one,  .zero, .zero, .ten,  .one,  .one]
  | 15 => ![.one,  .zero, .ten,  .one,  .zero, .ten]
  | 16 => ![.one,  .zero, .ten,  .one,  .one,  .one]
  | 17 => ![.one,  .one,  .zero, .zero, .zero, .ten]
  | 18 => ![.one,  .one,  .zero, .zero, .ten,  .one]
  | 19 => ![.one,  .one,  .zero, .ten,  .one,  .one]
  | 20 => ![.one,  .one,  .one,  .zero, .zero, .ten]
  | 21 => ![.one,  .one,  .one,  .zero, .ten,  .one]
  | 22 => ![.one,  .one,  .one,  .one,  .zero, .ten]
  | 23 => ![.one,  .one,  .one,  .one,  .one,  .one]
  | 24 => ![.ten,  .one,  .zero, .zero, .zero, .zero]
  | 25 => ![.ten,  .one,  .zero, .ten,  .one,  .zero]
  | 26 => ![.ten,  .one,  .one,  .zero, .zero, .zero]
  | 27 => ![.ten,  .one,  .one,  .one,  .zero, .zero]
  | _  => ![.ten,  .one,  .one,  .one,  .one,  .zero]

private lemma exists_validStar_dec :
    ∀ a0 a1 a2 a3 a4 a5 : Fin 3,
      LocalValidEdges (mkEdgeVec a0 a1 a2 a3 a4 a5) →
      ∃ idx : Fin 29, ∀ k : ZMod 6, mkEdgeVec a0 a1 a2 a3 a4 a5 k = validStar idx k := by
  decide

/-- Every locally valid 6-edge star equals `validStar idx` for some `idx : Fin 29`. -/
lemma exists_validStar {e : ZMod 6 → PuzzleLabel} (hv : LocalValidEdges e) :
    ∃ idx : Fin 29, e = validStar idx := by
  have hef : e = mkEdgeVec (fin3OfLabel (e 0)) (fin3OfLabel (e 1)) (fin3OfLabel (e 2))
      (fin3OfLabel (e 3)) (fin3OfLabel (e 4)) (fin3OfLabel (e 5)) := by
    funext x
    rcases direction_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mkEdgeVec, labelOfFin3_fin3OfLabel]
  rw [hef] at hv ⊢
  obtain ⟨idx, hidx⟩ := exists_validStar_dec _ _ _ _ _ _ hv
  exact ⟨idx, funext hidx⟩

/-- **Self-intersection shortcut lemma (KTW Theorem 7, step 1):**
At any valid 6-edge star with two gentle routes `(ki₁, ko₁)` and `(ki₂, ko₂)`,
at least one cross-connection `(ki₁, ko₂)` or `(ki₂, ko₁)` is also a gentle turn. -/
private lemma validStar_cross_gentle_dec :
    ∀ (idx : Fin 29) (ki₁ ko₁ : ZMod 6),
      (LocalIn (validStar idx) (ki₁ + 3) ∧ IsGentleTurn ki₁ ko₁ ∧ LocalOut (validStar idx) ko₁) →
      ∀ (ki₂ ko₂ : ZMod 6),
      (LocalIn (validStar idx) (ki₂ + 3) ∧ IsGentleTurn ki₂ ko₂ ∧ LocalOut (validStar idx) ko₂) →
      IsGentleTurn ki₁ ko₂ ∨ IsGentleTurn ki₂ ko₁ := by
  decide

/-- If two gentle paths pass through the same vertex, then the first incoming edge and the second
outgoing edge form a gentle turn, or the second incoming edge and the first outgoing edge do. -/
lemma local_cross_gentle {e : ZMod 6 → PuzzleLabel} (hv : LocalValidEdges e)
    {ki₁ ko₁ ki₂ ko₂ : ZMod 6}
    (hi₁ : LocalIn e (ki₁ + 3)) (ho₁ : LocalOut e ko₁) (hg₁ : IsGentleTurn ki₁ ko₁)
    (hi₂ : LocalIn e (ki₂ + 3)) (ho₂ : LocalOut e ko₂) (hg₂ : IsGentleTurn ki₂ ko₂) :
    IsGentleTurn ki₁ ko₂ ∨ IsGentleTurn ki₂ ko₁ := by
  obtain ⟨idx, rfl⟩ := exists_validStar hv
  exact validStar_cross_gentle_dec idx ki₁ ko₁ ⟨hi₁, hg₁, ho₁⟩ ki₂ ko₂ ⟨hi₂, hg₂, ho₂⟩

/-- **Local form of the chordless lemma (step 2 of the proof of KTW Theorem 7):**
If two adjacent valid stars `eu` (at `u`) and `ev` (at `v = u + u d`) share a valid pair of
adjacent sectors along `d`, have gentle turns `(ki_u, ko_u)` and `(ki_v, ko_v)` with
`ko_u, ki_v ∈ {d + 2, d + 3, d + 4}`, and admit neither the shortcut `v → u` nor `u → v`,
then `(ki_u, ko_v) ∈ {(d + 4, d + 2), (d + 2, d + 4)}` (which forces `u - u ki_u = v + u ko_v`). -/
private lemma validStar_chord_cases_dec :
    ∀ (iu iv : Fin 29) (d : ZMod 6),
      validStar iu d = validStar iv (d + 3) →
      ValidSector d (validStar iu d) (validStar iv (d + 2)) (validStar iu (d + 1)) →
      ValidSector (d - 1) (validStar iu (d - 1)) (validStar iv (d + 4)) (validStar iu d) →
      ∀ (ko_u : ZMod 6), (ko_u = d + 2 ∨ ko_u = d + 3 ∨ ko_u = d + 4) →
        LocalOut (validStar iu) ko_u →
      ∀ (ki_u : ZMod 6), IsGentleTurn ki_u ko_u → LocalIn (validStar iu) (ki_u + 3) →
      ∀ (ki_v : ZMod 6), (ki_v = d + 2 ∨ ki_v = d + 3 ∨ ki_v = d + 4) →
        LocalIn (validStar iv) (ki_v + 3) →
      ∀ (ko_v : ZMod 6), IsGentleTurn ki_v ko_v → LocalOut (validStar iv) ko_v →
      ¬ (LocalIn (validStar iu) d ∧ IsGentleTurn ki_v (d + 3) ∧ IsGentleTurn (d + 3) ko_u) →
      ¬ (LocalOut (validStar iu) d ∧ IsGentleTurn ki_u d ∧ IsGentleTurn d ko_v) →
      (ki_u = d + 4 ∧ ko_v = d + 2) ∨ (ki_u = d + 2 ∧ ko_v = d + 4) := by
  decide

/-- The previous finite check restated for arbitrary valid stars `eu` and `ev`. -/
lemma local_chord_cases {eu ev : ZMod 6 → PuzzleLabel}
    (hvu : LocalValidEdges eu) (hvv : LocalValidEdges ev)
    {d ki_u ko_u ki_v ko_v : ZMod 6}
    (hsh : eu d = ev (d + 3))
    (hs1 : ValidSector d (eu d) (ev (d + 2)) (eu (d + 1)))
    (hs2 : ValidSector (d - 1) (eu (d - 1)) (ev (d + 4)) (eu d))
    (hi_u : LocalIn eu (ki_u + 3)) (ho_u : LocalOut eu ko_u) (hg_u : IsGentleTurn ki_u ko_u)
    (hi_v : LocalIn ev (ki_v + 3)) (ho_v : LocalOut ev ko_v) (hg_v : IsGentleTurn ki_v ko_v)
    (hko_u : ko_u = d + 2 ∨ ko_u = d + 3 ∨ ko_u = d + 4)
    (hki_v : ki_v = d + 2 ∨ ki_v = d + 3 ∨ ki_v = d + 4)
    (hno1 : ¬ (LocalIn eu d ∧ IsGentleTurn ki_v (d + 3) ∧ IsGentleTurn (d + 3) ko_u))
    (hno2 : ¬ (LocalOut eu d ∧ IsGentleTurn ki_u d ∧ IsGentleTurn d ko_v)) :
    (ki_u = d + 4 ∧ ko_v = d + 2) ∨ (ki_u = d + 2 ∧ ko_v = d + 4) := by
  obtain ⟨iu, rfl⟩ := exists_validStar hvu
  obtain ⟨iv, rfl⟩ := exists_validStar hvv
  exact validStar_chord_cases_dec iu iv d hsh hs1 hs2
    ko_u hko_u ho_u ki_u hg_u hi_u ki_v hki_v hi_v ko_v hg_v ho_v hno1 hno2

/-- The unique `.one`-labeled half-direction of the normal line at a vertex with star `e`
and gentle turn `(ki, ko)` (KTW §4.2, p. 18). -/
def normalDir (e : ZMod 6 → PuzzleLabel) (ki ko : ZMod 6) : ZMod 6 :=
  if ko + 4 ≠ ki + 3 ∧ e (ko + 4) = .one ∧ e (ko + 1) = .zero then ko + 4 else ko + 5

/-- The breathed label of a radial edge `(v, k)` at a vertex `v` of a chordless gentle cycle
(where `k ∉ {ko, ki + 3}` is a non-cycle radial direction at `v`). -/
def breatheRadial (kn ki ko k : ZMod 6) : PuzzleLabel :=
  if k = kn then .zero
  else if k = kn + 3 then .one
  else if k = (if kn = ko + 4 then ko + 5 else ko + 1) then .ten
  else if kn = ki + 4 then .one else .zero

/-- The breathed label of a cycle edge `(v, ko)` along a chordless gentle cycle. -/
def breatheCycleEdge (kn ko : ZMod 6) : PuzzleLabel :=
  if kn = ko + 4 then .one else .zero

/-- Basic properties of `normalDir` on any valid star with a gentle turn `(ki, ko)`. -/
private lemma validStar_normalDir_spec_dec :
    ∀ (idx : Fin 29) (ki ko : ZMod 6),
      LocalIn (validStar idx) (ki + 3) → LocalOut (validStar idx) ko → IsGentleTurn ki ko →
      let kn := normalDir (validStar idx) ki ko
      (kn = ko + 4 ∨ kn = ko + 5) ∧ (kn = ki + 4 ∨ kn = ki + 5) ∧
      validStar idx kn = .one ∧ validStar idx (kn + 3) = .zero ∧
      kn ≠ ko ∧ kn ≠ ki + 3 ∧ kn + 3 ≠ ko ∧ kn + 3 ≠ ki + 3 := by
  decide

/-- The previous finite check restated for an arbitrary valid star `e`. -/
lemma local_normalDir_spec {e : ZMod 6 → PuzzleLabel} (hv : LocalValidEdges e)
    {ki ko : ZMod 6}
    (hi : LocalIn e (ki + 3)) (ho : LocalOut e ko) (hg : IsGentleTurn ki ko) :
    let kn := normalDir e ki ko
    (kn = ko + 4 ∨ kn = ko + 5) ∧ (kn = ki + 4 ∨ kn = ki + 5) ∧
    e kn = .one ∧ e (kn + 3) = .zero ∧
    kn ≠ ko ∧ kn ≠ ki + 3 ∧ kn + 3 ≠ ko ∧ kn + 3 ≠ ki + 3 := by
  obtain ⟨idx, rfl⟩ := exists_validStar hv
  exact validStar_normalDir_spec_dec idx ki ko hi ho hg

/-- Breathing preserves `ValidSector` on every sector around `v` that does not contain the
incoming cycle edge `ki + 3` or the outgoing cycle edge `ko` (so the outer edge is unchanged). -/
private lemma validStar_breathe_one_vtx_dec :
    ∀ (idx : Fin 29) (ki ko k : ZMod 6) (ob : Fin 3),
      LocalIn (validStar idx) (ki + 3) → LocalOut (validStar idx) ko → IsGentleTurn ki ko →
      ValidSector k (validStar idx k) (labelOfFin3 ob) (validStar idx (k + 1)) →
      k ≠ ko → k ≠ ki + 3 → k + 1 ≠ ko → k + 1 ≠ ki + 3 →
      let kn := normalDir (validStar idx) ki ko
      ValidSector k (breatheRadial kn ki ko k) (labelOfFin3 ob)
        (breatheRadial kn ki ko (k + 1)) := by
  decide

/-- The previous finite check restated for an arbitrary valid star `e` and outer label `ob`. -/
lemma local_breathe_one_vtx {e : ZMod 6 → PuzzleLabel} (hv : LocalValidEdges e)
    {ki ko k : ZMod 6} {ob : PuzzleLabel}
    (hi : LocalIn e (ki + 3)) (ho : LocalOut e ko) (hg : IsGentleTurn ki ko)
    (hsec : ValidSector k (e k) ob (e (k + 1)))
    (hk1 : k ≠ ko) (hk2 : k ≠ ki + 3) (hk3 : k + 1 ≠ ko) (hk4 : k + 1 ≠ ki + 3) :
    let kn := normalDir e ki ko
    ValidSector k (breatheRadial kn ki ko k) ob (breatheRadial kn ki ko (k + 1)) := by
  obtain ⟨idx, rfl⟩ := exists_validStar hv
  have hsec' : ValidSector k (validStar idx k) (labelOfFin3 (fin3OfLabel ob))
      (validStar idx (k + 1)) := by
    rw [labelOfFin3_fin3OfLabel]; exact hsec
  simpa [labelOfFin3_fin3OfLabel] using
    validStar_breathe_one_vtx_dec idx ki ko k (fin3OfLabel ob) hi ho hg hsec' hk1 hk2 hk3 hk4

/-- Breathing preserves `ValidSector` on the two sectors sharing a cycle edge `u → v` along
direction `d` (KTW Lemma 6, Figure 13 assemblages). -/
private lemma validStar_breathe_two_vtx_dec :
    ∀ (iu : Fin 29) (d : ZMod 6), LocalOut (validStar iu) d →
      ∀ (iv : Fin 29), LocalIn (validStar iv) (d + 3) →
      validStar iu d = validStar iv (d + 3) →
      ValidSector d (validStar iu d) (validStar iv (d + 2)) (validStar iu (d + 1)) →
      ValidSector (d - 1) (validStar iu (d - 1)) (validStar iv (d + 4)) (validStar iu d) →
      ∀ (ki_u : ZMod 6), IsGentleTurn ki_u d → LocalIn (validStar iu) (ki_u + 3) →
      ∀ (ko_v : ZMod 6), IsGentleTurn d ko_v → LocalOut (validStar iv) ko_v →
      let kn_u := normalDir (validStar iu) ki_u d
      let kn_v := normalDir (validStar iv) d ko_v
      ValidSector d (breatheCycleEdge kn_u d)
        (breatheRadial kn_v d ko_v (d + 2))
        (breatheRadial kn_u ki_u d (d + 1)) ∧
      ValidSector (d - 1) (breatheRadial kn_u ki_u d (d - 1))
        (breatheRadial kn_v d ko_v (d + 4))
        (breatheCycleEdge kn_u d) := by
  decide

/-- The previous finite check restated for arbitrary valid stars `eu` and `ev`. -/
lemma local_breathe_two_vtx {eu ev : ZMod 6 → PuzzleLabel}
    (hvu : LocalValidEdges eu) (hvv : LocalValidEdges ev)
    {d ki_u ko_v : ZMod 6}
    (hsh : eu d = ev (d + 3))
    (hs1 : ValidSector d (eu d) (ev (d + 2)) (eu (d + 1)))
    (hs2 : ValidSector (d - 1) (eu (d - 1)) (ev (d + 4)) (eu d))
    (hi_u : LocalIn eu (ki_u + 3)) (ho_u : LocalOut eu d) (hg_u : IsGentleTurn ki_u d)
    (hi_v : LocalIn ev (d + 3)) (ho_v : LocalOut ev ko_v) (hg_v : IsGentleTurn d ko_v) :
    let kn_u := normalDir eu ki_u d
    let kn_v := normalDir ev d ko_v
    ValidSector d (breatheCycleEdge kn_u d)
      (breatheRadial kn_v d ko_v (d + 2))
      (breatheRadial kn_u ki_u d (d + 1)) ∧
    ValidSector (d - 1) (breatheRadial kn_u ki_u d (d - 1))
      (breatheRadial kn_v d ko_v (d + 4))
      (breatheCycleEdge kn_u d) := by
  obtain ⟨iu, rfl⟩ := exists_validStar hvu
  obtain ⟨iv, rfl⟩ := exists_validStar hvv
  exact validStar_breathe_two_vtx_dec iu d ho_u iv hi_v hsh hs1 hs2
    ki_u hg_u hi_u ko_v hg_v ho_v

/-! ### 1b. Fast finite direction & sector rotation helpers -/

private lemma zmod6_add_three_twice (k : ZMod 6) : k + 3 + 3 = k := by
  revert k; decide

private lemma u_ne_zero (k : ZMod 6) : u k ≠ 0 := by
  revert k; decide

private lemma u_eq_u_iff {k₁ k₂ : ZMod 6} : u k₁ = u k₂ ↔ k₁ = k₂ := by
  revert k₁ k₂; decide

private lemma u_add_eq_zero_iff {k₁ k₂ : ZMod 6} : u k₁ + u k₂ = 0 ↔ k₂ = k₁ + 3 := by
  revert k₁ k₂; decide

private lemma not_isGentleTurn_add_two (k : ZMod 6) : ¬ IsGentleTurn k (k + 2) := by
  revert k; decide

private lemma not_isGentleTurn_add_three (k : ZMod 6) : ¬ IsGentleTurn k (k + 3) := by
  revert k; decide

private lemma not_isGentleTurn_add_four (k : ZMod 6) : ¬ IsGentleTurn k (k + 4) := by
  revert k; decide

private lemma zmod6_not_234 {d x : ZMod 6} (h : ¬ (x = d + 2 ∨ x = d + 3 ∨ x = d + 4)) :
    x = d ∨ x = d + 1 ∨ x = d - 1 := by
  revert d x h; decide

private lemma validSector_rot1 :
    ∀ (m : ZMod 6) (e1 e2 e3 : PuzzleLabel),
      ValidSector (m + 2) e2 e3 e1 → ValidSector m e1 e2 e3 := by
  decide

private lemma validSector_rot2 :
    ∀ (m : ZMod 6) (e1 e2 e3 : PuzzleLabel),
      ValidSector (m + 4) e3 e1 e2 → ValidSector m e1 e2 e3 := by
  decide

private lemma u_add_one_add_sub_one (d : ZMod 6) : u (d + 1) + u (d - 1) = u d := by
  revert d; decide

private lemma u_sub_one_add_add_one (d : ZMod 6) : u (d - 1) + u (d + 1) = u d := by
  revert d; decide

private lemma u_add_u_add_one_three (d : ZMod 6) : u d + u (d + 1 + 3) = u (d - 1) := by
  revert d; decide

private lemma u_add_u_sub_one_three (d : ZMod 6) : u d + u (d - 1 + 3) = u (d + 1) := by
  revert d; decide

private lemma u_add_four_three (d : ZMod 6) : u (d + 4 + 3) = u d + u (d + 2) := by
  revert d; decide

private lemma u_add_two_three (d : ZMod 6) : u (d + 2 + 3) = u d + u (d + 4) := by
  revert d; decide

private lemma u_add_u_two (k : ZMod 6) : u k + u (k + 2) = u (k + 1) := by
  revert k; decide

private lemma u_add_u_four (d : ZMod 6) : u d + u (d + 4) = u (d - 1) := by
  revert d; decide

private lemma u_add_one_add_five (k : ZMod 6) : u (k + 1) + u (k + 4 + 1) = u k := by
  revert k; decide

private lemma zmod6_add_one_ne_self (d : ZMod 6) : d + 1 ≠ d := by
  revert d; decide

private lemma zmod6_sub_one_ne_self (d : ZMod 6) : d - 1 ≠ d := by
  revert d; decide

private lemma zmod6_add_two_ne_add_three (d : ZMod 6) : d + 2 ≠ d + 3 := by
  revert d; decide

private lemma zmod6_add_four_ne_add_three (d : ZMod 6) : d + 4 ≠ d + 3 := by
  revert d; decide

private lemma inner_add_u_mem_tri {n : ℕ} {p : Vtx} (hp : p ∈ TriGrid.Inner n) (k : ZMod 6) :
    p + u k ∈ Tri n := by
  rcases hp with ⟨h1, h2, h3⟩
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Tri, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
      u_zero, u_one, u_two, u_three, u_four, u_five]; omega)

private lemma zmod6_sub_one_eq_add_one_four (d : ZMod 6) : d - 1 = (d + 1) + 4 := by
  revert d; decide

private lemma zmod6_add_two_eq_add_four_four (d : ZMod 6) : d + 2 = (d + 4) + 4 := by
  revert d; decide

private lemma zmod6_add_three_four (k : ZMod 6) : (k + 3 : ZMod 6) + 4 = k + 1 := by
  revert k; decide

private lemma zmod6_add_five_four (k : ZMod 6) : (k + 5 : ZMod 6) + 4 = k + 3 := by
  revert k; decide

private lemma gentle_covers_three_pairs :
    ∀ (ki ko : ZMod 6), IsGentleTurn ki ko →
      (∃ d : ZMod 6, (d = 4 ∨ d = 5) ∧
        (d = ki + 3 ∨ d = ki + 3 + 1 ∨ d = ki + 3 - 1 ∨ d = ko ∨ d = ko + 1 ∨ d = ko - 1)) ∧
      (∃ d : ZMod 6, (d = 2 ∨ d = 3) ∧
        (d = ki + 3 ∨ d = ki + 3 + 1 ∨ d = ki + 3 - 1 ∨ d = ko ∨ d = ko + 1 ∨ d = ko - 1)) ∧
      (∃ d : ZMod 6, (d = 0 ∨ d = 1) ∧
        (d = ki + 3 ∨ d = ki + 3 + 1 ∨ d = ki + 3 - 1 ∨ d = ko ∨ d = ko + 1 ∨ d = ko - 1)) := by
  decide

/-! ### 2. Gentle cycles, minimality, simplicity, chordlessness, and breathing -/

/-- No gentle turn of two interior rhombi can occur at a boundary vertex of `Tri n`:
every vertex on a gentle cycle lies strictly inside `TriGrid.Inner n`. -/
lemma inner_of_rhombIn_gentle {n : ℕ} {p : Vtx} {ki ko : ZMod 6}
    (hi : RhombIn n p (ki + 3)) (ho : RhombIn n p ko) (hg : IsGentleTurn ki ko) :
    p ∈ TriGrid.Inner n := by
  have hmem : ∀ d : ZMod 6,
      (d = ki + 3 ∨ d = ki + 3 + 1 ∨ d = ki + 3 - 1 ∨ d = ko ∨ d = ko + 1 ∨ d = ko - 1) →
      p + u d ∈ Tri n := by
    rintro d (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hi.2.1
    · exact hi.2.2.1
    · exact hi.2.2.2
    · exact ho.2.1
    · exact ho.2.2.1
    · exact ho.2.2.2
  obtain ⟨⟨d1, hd1, hm1⟩, ⟨d2, hd2, hm2⟩, ⟨d3, hd3, hm3⟩⟩ := gentle_covers_three_pairs ki ko hg
  have h1 := hmem d1 hm1
  have h2 := hmem d2 hm2
  have h3 := hmem d3 hm3
  refine ⟨?_, ?_, ?_⟩
  · rcases hd1 with rfl | rfl
    · simp only [Tri, Set.mem_ofPred_eq, u_four, Prod.fst_add, Prod.snd_add] at h1; omega
    · simp only [Tri, Set.mem_ofPred_eq, u_five, Prod.fst_add, Prod.snd_add] at h1; omega
  · rcases hd2 with rfl | rfl
    · simp only [Tri, Set.mem_ofPred_eq, u_two, Prod.fst_add, Prod.snd_add] at h2; omega
    · simp only [Tri, Set.mem_ofPred_eq, u_three, Prod.fst_add, Prod.snd_add] at h2; omega
  · rcases hd3 with rfl | rfl
    · simp only [Tri, Set.mem_ofPred_eq, u_zero, Prod.fst_add, Prod.snd_add] at h3; omega
    · simp only [Tri, Set.mem_ofPred_eq, u_one, Prod.fst_add, Prod.snd_add] at h3; omega

/-- A closed gentle cycle of length `L ≥ 1` in a puzzle `P`. -/
structure GentleCycle {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K) (L : ℕ) where
  pos : 0 < L
  v : Fin L → Vtx
  d : Fin L → ZMod 6
  step : ∀ i : Fin L,
    P.GentleStep (v i, d i) (v ⟨(i.val + 1) % L, Nat.mod_lt _ pos⟩,
      d ⟨(i.val + 1) % L, Nat.mod_lt _ pos⟩)

namespace GentleCycle

variable {n : ℕ} {I J K : Finset ℕ} {P : Puzzle n I J K} {L : ℕ}

/-- Cyclic successor index in `Fin L`. -/
def next (γ : GentleCycle P L) (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ γ.pos⟩

/-- Cyclic predecessor index in `Fin L`. -/
def prev (γ : GentleCycle P L) (i : Fin L) : Fin L :=
  ⟨(i.val + L - 1) % L, Nat.mod_lt _ γ.pos⟩

/-- The successor of the predecessor of `i` is `i`. -/
lemma next_prev (γ : GentleCycle P L) (i : Fin L) : γ.next (γ.prev i) = i := by
  ext; simp only [next, prev]
  have hi := i.isLt
  have h1 : (i.val + L - 1) % L + 1 = if i.val = 0 then L else i.val := by
    by_cases h0 : i.val = 0
    · rw [h0]; simp [Nat.mod_eq_of_lt (show L - 1 < L by omega)]; omega
    · have hlt : i.val - 1 < L := by omega
      have heq : i.val + L - 1 = (i.val - 1) + L := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; simp [h0]; omega
  rw [h1]; split_ifs with h0
  · simp [h0]
  · exact Nat.mod_eq_of_lt hi

/-- The predecessor of the successor of `i` is `i`. -/
lemma prev_next (γ : GentleCycle P L) (i : Fin L) : γ.prev (γ.next i) = i := by
  ext; simp only [next, prev]
  have hi := i.isLt
  by_cases hlast : i.val + 1 = L
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show L - 1 < L by omega)]; omega
  · have hlt : i.val + 1 < L := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : i.val + 1 + L - 1 = i.val + L := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- The next vertex is one step from `γ.v i` in the direction `γ.d i`. -/
lemma v_next (γ : GentleCycle P L) (i : Fin L) :
    γ.v (γ.next i) = γ.v i + u (γ.d i) := (γ.step i).2.2.1

/-- Every edge of a gentle cycle is an oriented region edge. -/
lemma isRegEdge (γ : GentleCycle P L) (i : Fin L) :
    P.IsRegEdge (γ.v i) (γ.d i) := (γ.step i).1

/-- Consecutive edges of a gentle cycle form a gentle turn. -/
lemma isGentleTurn (γ : GentleCycle P L) (i : Fin L) :
    IsGentleTurn (γ.d (γ.prev i)) (γ.d i) := by
  have h : IsGentleTurn (γ.d (γ.prev i)) (γ.d (γ.next (γ.prev i))) := (γ.step (γ.prev i)).2.2.2
  rwa [γ.next_prev] at h

/-- One step from the previous vertex in its direction leads to `γ.v i`. -/
lemma v_prev_add (γ : GentleCycle P L) (i : Fin L) :
    γ.v (γ.prev i) + u (γ.d (γ.prev i)) = γ.v i := by
  have h := γ.v_next (γ.prev i)
  rw [γ.next_prev] at h
  exact h.symm

/-- The previous vertex is the neighbour of `γ.v i` in the reversed incoming direction. -/
lemma v_prev_eq (γ : GentleCycle P L) (i : Fin L) :
    γ.v (γ.prev i) = γ.v i + u (γ.d (γ.prev i) + 3) := by
  rw [← γ.v_prev_add i, add_u_add_u_three]

/-- Every vertex of a gentle cycle is an interior vertex of `Tri n`. -/
lemma mem_inner (γ : GentleCycle P L) (i : Fin L) : γ.v i ∈ TriGrid.Inner n := by
  have ho : RhombIn n (γ.v i) (γ.d i) := (γ.isRegEdge i).1
  have hpr : RhombIn n (γ.v (γ.prev i)) (γ.d (γ.prev i)) := (γ.isRegEdge (γ.prev i)).1
  have hi : RhombIn n (γ.v i) (γ.d (γ.prev i) + 3) := by
    have := hpr.swap
    rwa [γ.v_prev_add i] at this
  exact inner_of_rhombIn_gentle hi ho (γ.isGentleTurn i)

/-- The six labels around a vertex of a gentle cycle form a valid star. -/
lemma localValidEdges (γ : GentleCycle P L) (i : Fin L) :
    LocalValidEdges (P.edgeDir (γ.v i)) :=
  localValidEdges_of_localValid (P.localValid_of_inner (γ.mem_inner i))

/-- The direction `γ.d i` is locally outgoing at `γ.v i`. -/
lemma localOut (γ : GentleCycle P L) (i : Fin L) :
    LocalOut (P.edgeDir (γ.v i)) (γ.d i) :=
  (P.localOut_iff_isRegEdge (γ.mem_inner i) (γ.d i)).mpr (γ.isRegEdge i)

/-- The reversed previous direction is locally incoming at `γ.v i`. -/
lemma localIn (γ : GentleCycle P L) (i : Fin L) :
    LocalIn (P.edgeDir (γ.v i)) (γ.d (γ.prev i) + 3) := by
  rw [P.localIn_iff_isRegEdge_rev (γ.mem_inner i)]
  rw [← γ.v_prev_eq i, zmod6_add_three_twice]
  exact γ.isRegEdge (γ.prev i)

/-- Every gentle cycle has length at least 2 (since `v i + u (d i) ≠ v i`). -/
lemma two_le_len (γ : GentleCycle P L) : 2 ≤ L := by
  by_contra hlt
  have hL : L = 1 := by have := γ.pos; omega
  subst hL
  have h0 := γ.v_next ⟨0, by omega⟩
  have hn : γ.next ⟨0, by omega⟩ = ⟨0, by omega⟩ := by ext; simp [next]
  rw [hn] at h0
  have hu0 : u (γ.d ⟨0, by omega⟩) = 0 := by
    have := congrArg (· - γ.v ⟨0, by omega⟩) h0
    simpa using this.symm
  exact u_ne_zero _ hu0

/-- Every gentle cycle has length at least 3 (no 2-cycle since `d i + 3` is not a gentle turn
from `d i`). -/
lemma three_le_len (γ : GentleCycle P L) : 3 ≤ L := by
  have h2 := γ.two_le_len
  by_contra hlt
  have hL : L = 2 := by omega
  subst hL
  have h0 := γ.v_next ⟨0, by omega⟩
  have h1 := γ.v_next ⟨1, by omega⟩
  have hn0 : γ.next ⟨0, by omega⟩ = ⟨1, by omega⟩ := by ext; simp [next]
  have hn1 : γ.next ⟨1, by omega⟩ = ⟨0, by omega⟩ := by ext; simp [next]
  rw [hn0] at h0; rw [hn1] at h1
  have hsum : u (γ.d ⟨0, by omega⟩) + u (γ.d ⟨1, by omega⟩) = 0 := by
    rw [h0, add_assoc] at h1
    have := congrArg (· - γ.v ⟨0, by omega⟩) h1
    simpa using this.symm
  have hd1 : γ.d ⟨1, by omega⟩ = γ.d ⟨0, by omega⟩ + 3 := u_add_eq_zero_iff.mp hsum
  have hg : IsGentleTurn (γ.d ⟨0, by omega⟩) (γ.d ⟨1, by omega⟩) := by
    have h : IsGentleTurn (γ.d ⟨0, by omega⟩) (γ.d (γ.next ⟨0, by omega⟩)) :=
      (γ.step ⟨0, by omega⟩).2.2.2
    rwa [hn0] at h
  rw [hd1] at hg
  exact not_isGentleTurn_add_three _ hg

/-- Construct a `GentleCycle` from a `HasGentleLoop` witness. -/
theorem exists_of_hasGentleLoop {n : ℕ} {I J K : Finset ℕ} {P : Puzzle n I J K}
    (hloop : P.HasGentleLoop) : ∃ L, Nonempty (GentleCycle P L) := by
  obtain ⟨e₀, htr⟩ := hloop
  have hpath : ∀ a b, Relation.TransGen P.GentleStep a b →
      ∃ (l : List (Vtx × ZMod 6)) (hne : l ≠ []), l.head? = some a ∧
        (∀ idx : ℕ, (h : idx + 1 < l.length) →
          P.GentleStep (l[idx]'(by omega)) (l[idx + 1]'h)) ∧
        P.GentleStep (l[l.length - 1]'(by cases l with | nil => exact absurd rfl hne | cons _ _ => simp)) b := by
    intro a b h
    induction h with
    | single hab =>
      exact ⟨[a], by simp, rfl, fun idx h => by simp at h, by simpa using hab⟩
    | @tail b' c' _ hbc ih =>
      obtain ⟨l, hne, hhead, hchain, hlast⟩ := ih
      refine ⟨l ++ [b'], by simp, ?_, ?_, ?_⟩
      · cases l with
        | nil => contradiction
        | cons x xs => simpa using hhead
      · intro idx hlt
        simp only [List.length_append, List.length_singleton] at hlt
        by_cases h1 : idx + 1 < l.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
          exact hchain idx h1
        · have heq : idx + 1 = l.length := by omega
          have hidx : idx = l.length - 1 := by omega
          subst hidx
          have hlt0 : l.length - 1 < l.length := by
            cases l with | nil => contradiction | cons _ _ => simp
          rw [List.getElem_append_left hlt0]
          have hright : (l ++ [b'])[l.length - 1 + 1]'(by simp; omega) = b' := by
            have heq' : l.length - 1 + 1 = l.length := by omega
            simp [heq']
          rw [hright]
          exact hlast
      · simp [hbc]
  obtain ⟨l, hne, hhead, hchain, hlast⟩ := hpath e₀ e₀ htr
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
  refine ⟨l.length, ⟨⟨hpos, fun i => (l[i.val]'i.isLt).1, fun i => (l[i.val]'i.isLt).2, ?_⟩⟩⟩
  intro i
  by_cases hlast_i : i.val + 1 < l.length
  · have hmod : (i.val + 1) % l.length = i.val + 1 := Nat.mod_eq_of_lt hlast_i
    simpa [hmod] using hchain i.val hlast_i
  · have hi : i.val = l.length - 1 := by have := i.isLt; omega
    have hmod : (i.val + 1) % l.length = 0 := by
      have : i.val + 1 = l.length := by omega
      rw [this, Nat.mod_self]
    have h0 : l[0]'hpos = e₀ := by
      cases l with
      | nil => contradiction
      | cons x xs => simp at hhead; exact hhead
    have hlast' : P.GentleStep ((l[l.length - 1]'(by omega)).1, (l[l.length - 1]'(by omega)).2)
        (e₀.1, e₀.2) := by
      simpa [Prod.eta] using hlast
    simp only [hmod, h0]
    simpa only [hi] using hlast'

/-- Any `GentleCycle` yields `P.HasGentleLoop`. -/
theorem hasGentleLoop (γ : GentleCycle P L) : P.HasGentleLoop := by
  refine ⟨(γ.v ⟨0, γ.pos⟩, γ.d ⟨0, γ.pos⟩), ?_⟩
  have hreach : ∀ k : ℕ, 1 ≤ k → k ≤ L →
      Relation.TransGen P.GentleStep
        (γ.v ⟨0, γ.pos⟩, γ.d ⟨0, γ.pos⟩)
        (γ.v ⟨k % L, Nat.mod_lt _ γ.pos⟩, γ.d ⟨k % L, Nat.mod_lt _ γ.pos⟩) := by
    intro k hk1 hkL
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        simpa using Relation.TransGen.single (γ.step ⟨0, γ.pos⟩)
      · have hprev := ih (by omega) (by omega)
        have hlt : m < L := by omega
        have hfin : (⟨m % L, Nat.mod_lt _ γ.pos⟩ : Fin L) = ⟨m, hlt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [hfin] at hprev
        exact Relation.TransGen.tail hprev (γ.step ⟨m, hlt⟩)
  simpa [Nat.mod_self] using hreach L (Nat.succ_le_of_lt γ.pos) le_rfl

/-- Directed cyclic distance from `i` to `j` along `γ` (in `{0, …, L - 1}`). -/
def arcLen (_γ : GentleCycle P L) (i j : Fin L) : ℕ :=
  (j.val + L - i.val) % L

/-- The arc length is less than the length of the cycle. -/
lemma arcLen_lt (γ : GentleCycle P L) (i j : Fin L) : γ.arcLen i j < L :=
  Nat.mod_lt _ γ.pos

/-- The arc length is zero if and only if the endpoints agree. -/
lemma arcLen_eq_zero_iff (γ : GentleCycle P L) (i j : Fin L) :
    γ.arcLen i j = 0 ↔ i = j := by
  constructor
  · intro h
    unfold arcLen at h
    have hi := i.isLt; have hj := j.isLt
    by_cases hij : i.val ≤ j.val
    · have heq : j.val + L - i.val = (j.val - i.val) + L := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      ext; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rintro rfl; simp [arcLen]

/-- The two arcs between distinct indices have total length `L`. -/
lemma arcLen_add_symm (γ : GentleCycle P L) {i j : Fin L} (hne : i ≠ j) :
    γ.arcLen i j + γ.arcLen j i = L := by
  have hi := i.isLt; have hj := j.isLt
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  unfold arcLen
  by_cases hij : i.val < j.val
  · have h1 : j.val + L - i.val = (j.val - i.val) + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have h2 : i.val + L - j.val = (i.val - j.val) + L := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- The arc from an index to its successor has length one. -/
lemma arcLen_next_eq_one (γ : GentleCycle P L) (i : Fin L) :
    γ.arcLen i (γ.next i) = 1 := by
  have hL : 2 ≤ L := γ.two_le_len
  have hi := i.isLt
  unfold arcLen next
  dsimp only
  by_cases hlast : i.val + 1 = L
  · have hm : (i.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
    rw [hm, zero_add]
    have : L - i.val = 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · have hm : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    have : i.val + 1 + L - i.val = 1 + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The arc length is one if and only if `j` is the successor of `i`. -/
lemma arcLen_eq_one_iff (γ : GentleCycle P L) (i j : Fin L) :
    γ.arcLen i j = 1 ↔ j = γ.next i := by
  constructor
  · intro h
    have hi := i.isLt; have hj := j.isLt; have hL := γ.two_le_len
    unfold arcLen at h
    ext; simp only [next]
    by_cases hij : i.val ≤ j.val
    · have heq : j.val + L - i.val = (j.val - i.val) + L := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      have hjv : i.val + 1 = j.val := by omega
      rw [hjv, Nat.mod_eq_of_lt hj]
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      have h1 : i.val + 1 = L := by omega
      have h2 : j.val = 0 := by omega
      rw [h1, Nat.mod_self, h2]
  · rintro rfl; exact γ.arcLen_next_eq_one i

/-- Advancing `i` by the arc length from `i` to `j` gives `j`, modulo `L`. -/
lemma add_arcLen_mod (γ : GentleCycle P L) (i j : Fin L) :
    (i.val + γ.arcLen i j) % L = j.val := by
  have hi := i.isLt; have hj := j.isLt
  unfold arcLen
  by_cases hij : i.val ≤ j.val
  · have h1 : j.val + L - i.val = (j.val - i.val) + L := by omega
    have hm : (j.val + L - i.val) % L = j.val - i.val := by
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    have h2 : i.val + (j.val - i.val) = j.val := by omega
    rw [h2, Nat.mod_eq_of_lt hj]
  · have hm : (j.val + L - i.val) % L = j.val + L - i.val := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    have h2 : i.val + (j.val + L - i.val) = j.val + L := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Moving the start of a nontrivial arc one step forward shortens it by one. -/
lemma arcLen_next_left (γ : GentleCycle P L) {i j : Fin L} (hne : i ≠ j) :
    γ.arcLen (γ.next i) j + 1 = γ.arcLen i j := by
  have hi := i.isLt; have hj := j.isLt
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  unfold arcLen next
  dsimp only
  by_cases hlast : i.val + 1 = L
  · have hm : (i.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
    rw [hm, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have h1 : j.val + L - i.val = j.val + 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  · have hm : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    by_cases hij : i.val + 1 ≤ j.val
    · have ha : j.val + L - (i.val + 1) = (j.val - (i.val + 1)) + L := by omega
      have hb : j.val + L - i.val = (j.val - i.val) + L := by omega
      rw [ha, hb, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- Moving the end of a nontrivial arc one step back shortens it by one. -/
lemma arcLen_prev_right (γ : GentleCycle P L) {i j : Fin L} (hne : i ≠ j) :
    γ.arcLen i (γ.prev j) + 1 = γ.arcLen i j := by
  have hi := i.isLt; have hj := j.isLt
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  unfold arcLen prev
  dsimp only
  by_cases hj0 : j.val = 0
  · have hm : (j.val + L - 1) % L = L - 1 := by
      rw [hj0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hm, hj0, zero_add]
    have h1 : L - 1 + L - i.val = (L - 1 - i.val) + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have hm : (j.val + L - 1) % L = j.val - 1 := by
      have h1 : j.val + L - 1 = (j.val - 1) + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    by_cases hij : i.val ≤ j.val - 1
    · have ha : j.val - 1 + L - i.val = (j.val - 1 - i.val) + L := by omega
      have hb : j.val + L - i.val = (j.val - i.val) + L := by omega
      rw [ha, hb, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- Sub-cycle obtained by taking the directed arc from `i` to `j` (length `m = arcLen i j`)
when `γ.v j = γ.v i` and `IsGentleTurn (γ.d (γ.prev j)) (γ.d i)`. -/
def subCycle (γ : GentleCycle P L) {i j : Fin L} (hne : i ≠ j)
    (hv : γ.v j = γ.v i) (hturn : IsGentleTurn (γ.d (γ.prev j)) (γ.d i)) :
    GentleCycle P (γ.arcLen i j) where
  pos := by
    have h0 : γ.arcLen i j ≠ 0 := mt (γ.arcLen_eq_zero_iff i j).mp hne
    omega
  v := fun t => γ.v ⟨(i.val + t.val) % L, Nat.mod_lt _ γ.pos⟩
  d := fun t => γ.d ⟨(i.val + t.val) % L, Nat.mod_lt _ γ.pos⟩
  step := by
    intro t
    have hm_pos : 0 < γ.arcLen i j := by
      have h0 : γ.arcLen i j ≠ 0 := mt (γ.arcLen_eq_zero_iff i j).mp hne; omega
    have him : (i.val + γ.arcLen i j) % L = j.val := γ.add_arcLen_mod i j
    by_cases hlast : t.val + 1 < γ.arcLen i j
    · have hmod : (t.val + 1) % γ.arcLen i j = t.val + 1 := Nat.mod_eq_of_lt hlast
      have hidx : (⟨(i.val + (t.val + 1) % γ.arcLen i j) % L, Nat.mod_lt _ γ.pos⟩ : Fin L) =
          ⟨((i.val + t.val) % L + 1) % L, Nat.mod_lt _ γ.pos⟩ := by
        ext; simp only [hmod, Nat.mod_add_mod]
        have : i.val + (t.val + 1) = i.val + t.val + 1 := by omega
        rw [this]
      rw [hidx]
      exact γ.step ⟨(i.val + t.val) % L, Nat.mod_lt _ γ.pos⟩
    · have ht : t.val + 1 = γ.arcLen i j := by have := t.isLt; omega
      have hmod : (t.val + 1) % γ.arcLen i j = 0 := by rw [ht, Nat.mod_self]
      have hcur : (⟨(i.val + t.val) % L, Nat.mod_lt _ γ.pos⟩ : Fin L) = γ.prev j := by
        have hn : γ.next ⟨(i.val + t.val) % L, Nat.mod_lt _ γ.pos⟩ = j := by
          ext; simp only [next, Nat.mod_add_mod]
          have : i.val + t.val + 1 = i.val + γ.arcLen i j := by omega
          rw [this, him]
        exact (γ.prev_next _).symm.trans (congrArg γ.prev hn)
      have h0 : (⟨(i.val + (t.val + 1) % γ.arcLen i j) % L, Nat.mod_lt _ γ.pos⟩ : Fin L) = i := by
        ext; simp [hmod, Nat.mod_eq_of_lt i.isLt]
      rw [hcur, h0]
      exact ⟨γ.isRegEdge (γ.prev j), γ.isRegEdge i,
        ((γ.v_prev_add j).trans hv).symm, hturn⟩

/-- Shortcut cycle obtained by following the directed arc from `i` to `j` (length `m = arcLen i j`)
and then jumping from `γ.v j` directly to `γ.v i` along a `IsRegEdge` of direction `e_dir`. -/
def chordCycle (γ : GentleCycle P L) {i j : Fin L} (hne : i ≠ j) {e_dir : ZMod 6}
    (hstep_e : P.IsRegEdge (γ.v j) e_dir)
    (hv : γ.v i = γ.v j + u e_dir)
    (ht1 : IsGentleTurn (γ.d (γ.prev j)) e_dir)
    (ht2 : IsGentleTurn e_dir (γ.d i)) :
    GentleCycle P (γ.arcLen i j + 1) where
  pos := Nat.succ_pos _
  v := fun t =>
    if _ : t.val < γ.arcLen i j then γ.v ⟨(i.val + t.val) % L, Nat.mod_lt _ γ.pos⟩
    else γ.v j
  d := fun t =>
    if _ : t.val < γ.arcLen i j then γ.d ⟨(i.val + t.val) % L, Nat.mod_lt _ γ.pos⟩
    else e_dir
  step := by
    intro t
    have hm_pos : 0 < γ.arcLen i j := by
      have h0 : γ.arcLen i j ≠ 0 := mt (γ.arcLen_eq_zero_iff i j).mp hne; omega
    have him : (i.val + γ.arcLen i j) % L = j.val := γ.add_arcLen_mod i j
    by_cases h1 : t.val + 1 < γ.arcLen i j
    · have ht_lt : t.val < γ.arcLen i j := by omega
      have hmod : (t.val + 1) % (γ.arcLen i j + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [ht_lt, hmod, h1, dite_true]
      have hidx : (⟨(i.val + (t.val + 1)) % L, Nat.mod_lt _ γ.pos⟩ : Fin L) =
          ⟨((i.val + t.val) % L + 1) % L, Nat.mod_lt _ γ.pos⟩ := by
        ext; simp only [Nat.mod_add_mod]
        have : i.val + (t.val + 1) = i.val + t.val + 1 := by omega
        rw [this]
      rw [hidx]; exact γ.step ⟨(i.val + t.val) % L, Nat.mod_lt _ γ.pos⟩
    · by_cases h2 : t.val < γ.arcLen i j
      · have ht : t.val + 1 = γ.arcLen i j := by omega
        have hmod : (t.val + 1) % (γ.arcLen i j + 1) = γ.arcLen i j := by
          rw [ht, Nat.mod_eq_of_lt (by omega)]
        simp only [h2, hmod, lt_irrefl, dite_true, dite_false]
        have hcur : (⟨(i.val + t.val) % L, Nat.mod_lt _ γ.pos⟩ : Fin L) = γ.prev j := by
          have hn : γ.next ⟨(i.val + t.val) % L, Nat.mod_lt _ γ.pos⟩ = j := by
            ext; simp only [next, Nat.mod_add_mod]
            have : i.val + t.val + 1 = i.val + γ.arcLen i j := by omega
            rw [this, him]
          exact (γ.prev_next _).symm.trans (congrArg γ.prev hn)
        rw [hcur]
        exact ⟨γ.isRegEdge (γ.prev j), hstep_e, (γ.v_prev_add j).symm, ht1⟩
      · have ht : t.val = γ.arcLen i j := by have := t.isLt; omega
        have hmod : (t.val + 1) % (γ.arcLen i j + 1) = 0 := by rw [ht, Nat.mod_self]
        simp only [h2, hmod, hm_pos, dite_false, dite_true]
        have h0 : (⟨(i.val + 0) % L, Nat.mod_lt _ γ.pos⟩ : Fin L) = i := by
          ext; simp [Nat.mod_eq_of_lt i.isLt]
        rw [h0]
        exact ⟨hstep_e, γ.isRegEdge i, hv, ht2⟩

/-- **Simplicity of minimal gentle cycles (KTW Theorem 7, step 1):**
A gentle cycle of minimal length has pairwise distinct vertices. -/
theorem injective_of_min (γ : GentleCycle P L)
    (hmin : ∀ L', Nonempty (GentleCycle P L') → L ≤ L') :
    Function.Injective γ.v := by
  intro i j hv
  by_contra hne
  have hcross := local_cross_gentle (γ.localValidEdges i)
    (γ.localIn i) (γ.localOut i) (γ.isGentleTurn i)
    (by rw [hv]; exact γ.localIn j)
    (by rw [hv]; exact γ.localOut j)
    (γ.isGentleTurn j)
  rcases hcross with hg1 | hg2
  · have hlt : γ.arcLen j i < L := γ.arcLen_lt j i
    have hle := hmin (γ.arcLen j i) ⟨γ.subCycle (Ne.symm hne) hv hg1⟩
    omega
  · have hlt : γ.arcLen i j < L := γ.arcLen_lt i j
    have hle := hmin (γ.arcLen i j) ⟨γ.subCycle hne hv.symm hg2⟩
    omega

/-- **Chordlessness of minimal gentle cycles (KTW Theorem 7, step 2, topology-free):**
If `γ` has minimal length, the only pairs of vertices of `γ` at grid distance `1`
are consecutive in `γ`. -/
theorem chordless_of_min (γ : GentleCycle P L)
    (hmin : ∀ L', Nonempty (GentleCycle P L') → L ≤ L') :
    ∀ (i j : Fin L) (d : ZMod 6), γ.v j = γ.v i + u d →
      j = γ.next i ∨ i = γ.next j := by
  have hinj := γ.injective_of_min hmin
  by_contra hcontra
  push Not at hcontra
  have hex : ∃ m : ℕ, ∃ (i j : Fin L) (d : ZMod 6),
      γ.v j = γ.v i + u d ∧ j ≠ γ.next i ∧ i ≠ γ.next j ∧ γ.arcLen i j = m := by
    obtain ⟨i, j, d, hv, h1, h2⟩ := hcontra
    exact ⟨γ.arcLen i j, i, j, d, hv, h1, h2, rfl⟩
  classical
  set m := Nat.find hex
  obtain ⟨i, j, d, hv, hni1, hni2, hm0⟩ := Nat.find_spec hex
  have hm : γ.arcLen i j = m := hm0
  have hm_min : ∀ (i' j' : Fin L) (d' : ZMod 6),
      γ.v j' = γ.v i' + u d' → j' ≠ γ.next i' → i' ≠ γ.next j' → m ≤ γ.arcLen i' j' :=
    fun i' j' d' hv' h1 h2 => Nat.find_min' hex ⟨i', j', d', hv', h1, h2, rfl⟩
  have hij_ne : i ≠ j := by
    rintro rfl
    have hu0 : u d = 0 := by
      have := congrArg (· - γ.v i) hv; simpa using this.symm
    exact u_ne_zero d hu0
  have hm_ge2 : 2 ≤ m := by
    have h0 : m ≠ 0 := by rw [← hm]; exact mt (γ.arcLen_eq_zero_iff i j).mp hij_ne
    have h1 : m ≠ 1 := by rw [← hm]; exact mt (γ.arcLen_eq_one_iff i j).mp hni1
    omega
  have hji_ge2 : 2 ≤ γ.arcLen j i := by
    have h0 : γ.arcLen j i ≠ 0 := mt (γ.arcLen_eq_zero_iff j i).mp (Ne.symm hij_ne)
    have h1 : γ.arcLen j i ≠ 1 := mt (γ.arcLen_eq_one_iff j i).mp hni2
    omega
  have hsum_arc : m + γ.arcLen j i = L := by rw [← hm]; exact γ.arcLen_add_symm hij_ne
  -- Step A: `γ.d i ∈ {d + 2, d + 3, d + 4}` (otherwise `γ.next i` gives a shorter chord or 120° turn).
  have hko_u : γ.d i = d + 2 ∨ γ.d i = d + 3 ∨ γ.d i = d + 4 := by
    by_contra hbad
    have hcase : γ.d i = d ∨ γ.d i = d + 1 ∨ γ.d i = d - 1 := zmod6_not_234 hbad
    rcases hcase with hd0 | hd1 | hdm1
    · apply hni1; apply hinj; rw [γ.v_next i, hd0, hv]
    · have hv' : γ.v j = γ.v (γ.next i) + u (d - 1) := by
        rw [γ.v_next i, hd1, hv, add_assoc, u_add_one_add_sub_one]
      by_cases hcon : j = γ.next (γ.next i)
      · have hturn := γ.isGentleTurn (γ.next i)
        rw [γ.prev_next] at hturn
        have hd_next : γ.d (γ.next i) = d - 1 := by
          have hv2 := γ.v_next (γ.next i)
          rw [← hcon, hv'] at hv2
          exact u_eq_u_iff.mp (add_left_cancel hv2.symm)
        rw [hd1, hd_next, zmod6_sub_one_eq_add_one_four] at hturn
        exact not_isGentleTurn_add_four (d + 1) hturn
      · have hcon2 : γ.next i ≠ γ.next j := fun h => by
          have : i = j := by
            have h1 := congrArg γ.prev h; rwa [γ.prev_next, γ.prev_next] at h1
          exact hij_ne this
        have hlt : γ.arcLen (γ.next i) j + 1 = m := by
          rw [← hm]; exact γ.arcLen_next_left hij_ne
        have hle := hm_min (γ.next i) j (d - 1) hv' hcon hcon2
        omega
    · have hv' : γ.v j = γ.v (γ.next i) + u (d + 1) := by
        rw [γ.v_next i, hdm1, hv, add_assoc, u_sub_one_add_add_one]
      by_cases hcon : j = γ.next (γ.next i)
      · have hturn := γ.isGentleTurn (γ.next i)
        rw [γ.prev_next] at hturn
        have hd_next : γ.d (γ.next i) = d + 1 := by
          have hv2 := γ.v_next (γ.next i)
          rw [← hcon, hv'] at hv2
          exact u_eq_u_iff.mp (add_left_cancel hv2.symm)
        rw [hdm1, hd_next] at hturn
        have hdp : d + 1 = (d - 1) + 2 := by ring
        rw [hdp] at hturn
        exact not_isGentleTurn_add_two (d - 1) hturn
      · have hcon2 : γ.next i ≠ γ.next j := fun h => by
          have : i = j := by
            have h1 := congrArg γ.prev h; rwa [γ.prev_next, γ.prev_next] at h1
          exact hij_ne this
        have hlt : γ.arcLen (γ.next i) j + 1 = m := by
          rw [← hm]; exact γ.arcLen_next_left hij_ne
        have hle := hm_min (γ.next i) j (d + 1) hv' hcon hcon2
        omega
  -- Step B: `γ.d (γ.prev j) ∈ {d + 2, d + 3, d + 4}` (symmetric argument at `j`).
  have hki_v : γ.d (γ.prev j) = d + 2 ∨ γ.d (γ.prev j) = d + 3 ∨ γ.d (γ.prev j) = d + 4 := by
    by_contra hbad
    have hcase : γ.d (γ.prev j) = d ∨ γ.d (γ.prev j) = d + 1 ∨ γ.d (γ.prev j) = d - 1 :=
      zmod6_not_234 hbad
    rcases hcase with hd0 | hd1 | hdm1
    · apply hni1
      have : γ.prev j = i := hinj (by
        have h1 := γ.v_prev_add j; rw [hd0, hv] at h1
        exact add_right_cancel h1)
      rw [← this, γ.next_prev]
    · have hv' : γ.v (γ.prev j) = γ.v i + u (d - 1) := by
        rw [γ.v_prev_eq j, hd1, hv, add_assoc, u_add_u_add_one_three]
      by_cases hcon : γ.prev j = γ.next i
      · have hturn := γ.isGentleTurn (γ.prev j)
        have hdi : γ.d i = d - 1 := by
          have hv2 := γ.v_next i
          rw [← hcon, hv'] at hv2
          exact u_eq_u_iff.mp (add_left_cancel hv2.symm)
        have hpi : γ.prev (γ.prev j) = i := by rw [hcon, γ.prev_next]
        rw [hpi, hdi, hd1] at hturn
        have hdp : d + 1 = (d - 1) + 2 := by ring
        rw [hdp] at hturn
        exact not_isGentleTurn_add_two (d - 1) hturn
      · have hcon2 : i ≠ γ.next (γ.prev j) := by rw [γ.next_prev]; exact hij_ne
        have hlt : γ.arcLen i (γ.prev j) + 1 = m := by
          rw [← hm]; exact γ.arcLen_prev_right hij_ne
        have hle := hm_min i (γ.prev j) (d - 1) hv' hcon hcon2
        omega
    · have hv' : γ.v (γ.prev j) = γ.v i + u (d + 1) := by
        rw [γ.v_prev_eq j, hdm1, hv, add_assoc, u_add_u_sub_one_three]
      by_cases hcon : γ.prev j = γ.next i
      · have hturn := γ.isGentleTurn (γ.prev j)
        have hdi : γ.d i = d + 1 := by
          have hv2 := γ.v_next i
          rw [← hcon, hv'] at hv2
          exact u_eq_u_iff.mp (add_left_cancel hv2.symm)
        have hpi : γ.prev (γ.prev j) = i := by rw [hcon, γ.prev_next]
        rw [hpi, hdi, hdm1, zmod6_sub_one_eq_add_one_four] at hturn
        exact not_isGentleTurn_add_four (d + 1) hturn
      · have hcon2 : i ≠ γ.next (γ.prev j) := by rw [γ.next_prev]; exact hij_ne
        have hlt : γ.arcLen i (γ.prev j) + 1 = m := by
          rw [← hm]; exact γ.arcLen_prev_right hij_ne
        have hle := hm_min i (γ.prev j) (d + 1) hv' hcon hcon2
        omega
  -- Step C: Neither `j → i` (dir `d + 3`) nor `i → j` (dir `d`) can shortcut `γ`.
  have hno1 : ¬ (LocalIn (P.edgeDir (γ.v i)) d ∧ IsGentleTurn (γ.d (γ.prev j)) (d + 3) ∧
      IsGentleTurn (d + 3) (γ.d i)) := by
    rintro ⟨hin, ht1, ht2⟩
    have hreg : P.IsRegEdge (γ.v j) (d + 3) := by
      rw [hv]; exact (P.localIn_iff_isRegEdge_rev (γ.mem_inner i) d).mp hin
    have hvi : γ.v i = γ.v j + u (d + 3) := by rw [hv, add_u_add_u_three]
    have hle := hmin (γ.arcLen i j + 1) ⟨γ.chordCycle hij_ne hreg hvi ht1 ht2⟩
    omega
  have hno2 : ¬ (LocalOut (P.edgeDir (γ.v i)) d ∧ IsGentleTurn (γ.d (γ.prev i)) d ∧
      IsGentleTurn d (γ.d j)) := by
    rintro ⟨hout, ht1, ht2⟩
    have hreg : P.IsRegEdge (γ.v i) d :=
      (P.localOut_iff_isRegEdge (γ.mem_inner i) d).mp hout
    have hle := hmin (γ.arcLen j i + 1) ⟨γ.chordCycle (Ne.symm hij_ne) hreg hv ht1 ht2⟩
    omega
  -- Step D: Shared-edge compatibility between stars at `γ.v i` and `γ.v j`.
  have hsh : P.edgeDir (γ.v i) d = P.edgeDir (γ.v j) (d + 3) := by
    rw [hv, P.edgeDir_rev]
  have hs1 : ValidSector d (P.edgeDir (γ.v i) d) (P.edgeDir (γ.v j) (d + 2))
      (P.edgeDir (γ.v i) (d + 1)) := by
    have h := P.localValid_of_inner (γ.mem_inner i) d
    simpa [Puzzle.outerDir, hv] using h
  have hs2 : ValidSector (d - 1) (P.edgeDir (γ.v i) (d - 1)) (P.edgeDir (γ.v j) (d + 4))
      (P.edgeDir (γ.v i) d) := by
    have h := P.localValid_of_inner (γ.mem_inner i) (d - 1)
    have h1 : (d - 1 : ZMod 6) + 1 = d := by ring
    have h2 : P.outerDir (γ.v i) (d - 1) = P.edgeDir (γ.v j) (d + 4) := by
      simp only [Puzzle.outerDir, hv]
      have hdm : (d - 1 : ZMod 6) + 2 = d + 1 := by ring
      have hrev : P.edgeDir (γ.v i + u (d - 1)) (d + 1) =
          P.edgeDir (γ.v i + u (d - 1) + u (d + 1)) (d + 1 + 3) := (P.edgeDir_rev _ _).symm
      rw [hdm, hrev]
      have hu : u (d - 1) + u (d + 1) = u d := by
        rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hd4 : (d + 1 : ZMod 6) + 3 = d + 4 := by ring
      rw [add_assoc, hu, hd4]
    rw [h1, h2] at h; exact h
  -- Step E: Apply `local_chord_cases` → forces `γ.v (γ.prev i) = γ.v (γ.next j)`, contradiction.
  have hcases := local_chord_cases (γ.localValidEdges i) (γ.localValidEdges j)
    hsh hs1 hs2
    (γ.localIn i) (γ.localOut i) (γ.isGentleTurn i)
    (γ.localIn j) (γ.localOut j) (γ.isGentleTurn j)
    hko_u hki_v hno1 hno2
  rcases hcases with ⟨hki, hko⟩ | ⟨hki, hko⟩
  · have hveq : γ.v (γ.prev i) = γ.v (γ.next j) := by
      rw [γ.v_prev_eq i, γ.v_next j, hv, hki, hko, u_add_four_three, ← add_assoc]
    have hidx : γ.prev i = γ.next j := hinj hveq
    have hturn := γ.isGentleTurn (γ.prev i)
    rw [hidx, γ.prev_next, ← hidx, hki, hko] at hturn
    have h24 : d + 4 = (d + 2) + 2 := by ring
    rw [h24] at hturn
    exact not_isGentleTurn_add_two (d + 2) hturn
  · have hveq : γ.v (γ.prev i) = γ.v (γ.next j) := by
      rw [γ.v_prev_eq i, γ.v_next j, hv, hki, hko, u_add_two_three, ← add_assoc]
    have hidx : γ.prev i = γ.next j := hinj hveq
    have hturn := γ.isGentleTurn (γ.prev i)
    rw [hidx, γ.prev_next, ← hidx, hki, hko, zmod6_add_two_eq_add_four_four] at hturn
    exact not_isGentleTurn_add_four (d + 4) hturn

/-- Normal-line direction at vertex `i` of `γ`. -/
def kn (γ : GentleCycle P L) (i : Fin L) : ZMod 6 :=
  normalDir (P.edgeDir (γ.v i)) (γ.d (γ.prev i)) (γ.d i)

/-- **KTW Lemma 6 (Breathing a chordless simple gentle cycle):**
Given a simple, chordless gentle cycle `γ` in `P`, modifying the edges incident to `γ`
by the normal-line assemblage flip produces a valid puzzle `Q : Puzzle n I J K` with `Q ≠ P`. -/
theorem exists_ne_of_chordless (γ : GentleCycle P L)
    (hinj : Function.Injective γ.v)
    (hchord : ∀ (i j : Fin L) (d : ZMod 6), γ.v j = γ.v i + u d → j = γ.next i ∨ i = γ.next j) :
    ∃ Q : Puzzle n I J K, Q ≠ P := by
  classical
  -- Define the breathed edge label on any directed edge `(p, k)` of `Tri n`:
  let newDir : Vtx → ZMod 6 → PuzzleLabel := fun p k =>
    if h1 : ∃ i : Fin L, γ.v i = p then
      let i := Classical.choose h1
      if k = γ.d i then breatheCycleEdge (γ.kn i) (γ.d i)
      else if k = γ.d (γ.prev i) + 3 then breatheCycleEdge (γ.kn (γ.prev i)) (γ.d (γ.prev i))
      else breatheRadial (γ.kn i) (γ.d (γ.prev i)) (γ.d i) k
    else if h2 : ∃ j : Fin L, γ.v j = p + u k then
      let j := Classical.choose h2
      breatheRadial (γ.kn j) (γ.d (γ.prev j)) (γ.d j) (k + 3)
    else P.edgeDir p k
  -- Helper: evaluate `newDir` when `p = γ.v i`
  have hnew_at : ∀ (i : Fin L) (k : ZMod 6),
      newDir (γ.v i) k =
        if k = γ.d i then breatheCycleEdge (γ.kn i) (γ.d i)
        else if k = γ.d (γ.prev i) + 3 then breatheCycleEdge (γ.kn (γ.prev i)) (γ.d (γ.prev i))
        else breatheRadial (γ.kn i) (γ.d (γ.prev i)) (γ.d i) k := by
    intro i k
    have h1 : ∃ i' : Fin L, γ.v i' = γ.v i := ⟨i, rfl⟩
    simp only [newDir, h1, dite_true]
    have hch : Classical.choose h1 = i := hinj (Classical.choose_spec h1)
    rw [hch]
  -- Helper: evaluate `newDir` when `p ∉ range γ.v` and `p + u k = γ.v j`
  have hnew_to : ∀ {p : Vtx} {k : ZMod 6} {j : Fin L},
      (∀ i, γ.v i ≠ p) → γ.v j = p + u k →
      newDir p k = breatheRadial (γ.kn j) (γ.d (γ.prev j)) (γ.d j) (k + 3) := by
    intro p k j hnp hto
    have h1 : ¬ ∃ i, γ.v i = p := fun ⟨i, hi⟩ => hnp i hi
    have h2 : ∃ j', γ.v j' = p + u k := ⟨j, hto⟩
    simp only [newDir, h1, h2, dite_false, dite_true]
    have hch : Classical.choose h2 = j := hinj (Classical.choose_spec h2 |>.trans hto.symm)
    rw [hch]
  -- Helper: evaluate `newDir` when neither endpoint is on `γ`
  have hnew_off : ∀ {p : Vtx} {k : ZMod 6},
      (∀ i, γ.v i ≠ p) → (∀ j, γ.v j ≠ p + u k) →
      newDir p k = P.edgeDir p k := by
    intro p k h1 h2
    have hn1 : ¬ ∃ i, γ.v i = p := fun ⟨i, hi⟩ => h1 i hi
    have hn2 : ¬ ∃ j, γ.v j = p + u k := fun ⟨j, hj⟩ => h2 j hj
    simp only [newDir, hn1, hn2, dite_false]
  -- Symmetry: `newDir (p + u k) (k + 3) = newDir p k` for all `(p, k)`.
  have hnew_rev : ∀ (p : Vtx) (k : ZMod 6), newDir (p + u k) (k + 3) = newDir p k := by
    intro p k
    have hpp : p + u k + u (k + 3) = p := add_u_add_u_three p k
    have hk3 : (k + 3 : ZMod 6) + 3 = k := zmod6_add_three_twice k
    by_cases hp : ∃ i, γ.v i = p
    · obtain ⟨i, rfl⟩ := hp
      by_cases hq : ∃ j, γ.v j = γ.v i + u k
      · obtain ⟨j, hj⟩ := hq
        rw [← hj, hnew_at j (k + 3), hnew_at i k]
        rcases hchord i j k hj with rfl | hi_eq
        · have hkd : k = γ.d i := by
            have := hj.symm.trans (γ.v_next i)
            exact u_eq_u_iff.mp (add_left_cancel this)
          have hne : γ.d (γ.next i) ≠ k + 3 := by
            intro h
            have hg := γ.isGentleTurn (γ.next i)
            rw [γ.prev_next, h, ← hkd] at hg
            exact not_isGentleTurn_add_three k hg
          rw [hkd, γ.prev_next]
          have hne' : γ.d i + 3 ≠ γ.d (γ.next i) := fun h => hne (h.symm.trans (by rw [hkd]))
          simp [hne']
        · subst hi_eq
          have hkd : k = γ.d j + 3 := by
            have h1 := γ.v_next j
            rw [h1] at hj
            have h2 : γ.v j = γ.v j + (u (γ.d j) + u k) := by rw [← add_assoc]; exact hj
            have hu : u (γ.d j) + u k = 0 := by
              have := congrArg (· - γ.v j) h2; simpa using this.symm
            exact u_add_eq_zero_iff.mp hu
          have hne : γ.d j + 3 ≠ γ.d (γ.next j) := by
            intro h
            have hg := γ.isGentleTurn (γ.next j)
            rw [γ.prev_next, ← h] at hg
            exact not_isGentleTurn_add_three (γ.d j) hg
          rw [hkd, γ.prev_next, zmod6_add_three_twice]
          simp [hne]
      · push Not at hq
        rw [hnew_to hq hpp.symm, hnew_at i k, hk3]
        have hne1 : k ≠ γ.d i := fun h => hq (γ.next i) (by rw [γ.v_next i, h])
        have hne2 : k ≠ γ.d (γ.prev i) + 3 := fun h => hq (γ.prev i) (by rw [γ.v_prev_eq i, h])
        simp [hne1, hne2]
    · push Not at hp
      by_cases hq : ∃ j, γ.v j = p + u k
      · obtain ⟨j, hj⟩ := hq
        rw [← hj, hnew_at j (k + 3), hnew_to hp hj]
        have hne1 : k + 3 ≠ γ.d j := fun h => hp (γ.next j) (by rw [γ.v_next j, ← h, hj, hpp])
        have hne2 : k + 3 ≠ γ.d (γ.prev j) + 3 := fun h =>
          hp (γ.prev j) (by rw [γ.v_prev_eq j, ← h, hj, hpp])
        simp [hne1, hne2]
      · push Not at hq
        rw [hnew_off hq (by rw [hpp]; exact hp), hnew_off hp hq, P.edgeDir_rev]
  -- Helper: no three vertices of a unit triangle all lie on `γ`.
  have hno_tri_all : ∀ (a : Vtx) (k : ZMod 6),
      ¬ ((∃ i₁, γ.v i₁ = a) ∧ (∃ i₂, γ.v i₂ = a + u k) ∧ (∃ i₃, γ.v i₃ = a + u (k + 1))) := by
    rintro a k ⟨⟨i₁, rfl⟩, ⟨i₂, h2⟩, ⟨i₃, h3⟩⟩
    have h23 : γ.v i₃ = γ.v i₂ + u (k + 2) := by
      rw [h2, h3, add_assoc, u_add_u_two]
    have hc12 := hchord i₁ i₂ k h2
    have hc13 := hchord i₁ i₃ (k + 1) h3
    have hc23 := hchord i₂ i₃ (k + 2) h23
    have hturn_bad : ∀ (x y z : Fin L), y = γ.next x → z = γ.next y →
        (∃ m : ZMod 6, γ.v y = γ.v x + u m ∧ γ.v z = γ.v y + u (m + 2)) → False := by
      rintro x y z rfl rfl ⟨m, hxy, hyz⟩
      have hdx : γ.d x = m := u_eq_u_iff.mp (add_left_cancel ((γ.v_next x).symm.trans hxy))
      have hdy : γ.d (γ.next x) = m + 2 :=
        u_eq_u_iff.mp (add_left_cancel ((γ.v_next (γ.next x)).symm.trans hyz))
      have hg := γ.isGentleTurn (γ.next x)
      rw [γ.prev_next, hdx, hdy] at hg
      exact not_isGentleTurn_add_two m hg
    have hturn_bad' : ∀ (x y z : Fin L), y = γ.next x → z = γ.next y →
        (∃ m : ZMod 6, γ.v y = γ.v x + u m ∧ γ.v z = γ.v y + u (m + 4)) → False := by
      rintro x y z rfl rfl ⟨m, hxy, hyz⟩
      have hdx : γ.d x = m := u_eq_u_iff.mp (add_left_cancel ((γ.v_next x).symm.trans hxy))
      have hdy : γ.d (γ.next x) = m + 4 :=
        u_eq_u_iff.mp (add_left_cancel ((γ.v_next (γ.next x)).symm.trans hyz))
      have hg := γ.isGentleTurn (γ.next x)
      rw [γ.prev_next, hdx, hdy] at hg
      exact not_isGentleTurn_add_four m hg
    have h21 : γ.v i₁ = γ.v i₂ + u (k + 3) := by rw [h2, add_u_add_u_three]
    have h31 : γ.v i₁ = γ.v i₃ + u (k + 4) := by
      rw [h3, add_assoc]
      have hu : u (k + 1) + u (k + 4) = 0 := u_add_eq_zero_iff.mpr (by ring)
      rw [hu, add_zero]
    have h32 : γ.v i₂ = γ.v i₃ + u (k + 5) := by
      rw [h23, add_assoc]
      have hu : u (k + 2) + u (k + 5) = 0 := u_add_eq_zero_iff.mpr (by ring)
      rw [hu, add_zero]
    rcases hc12 with rfl | rfl
    · rcases hc23 with rfl | h2n
      · exact hturn_bad i₁ (γ.next i₁) (γ.next (γ.next i₁)) rfl rfl ⟨k, h2, h23⟩
      · have hi3 : i₁ = i₃ := by
          have := congrArg γ.prev h2n; rwa [γ.prev_next, γ.prev_next] at this
        subst hi3
        have hu0 : u (k + 1) = 0 := by
          have := congrArg (· - γ.v i₁) h3; simpa using this.symm
        exact u_ne_zero _ hu0
    · rcases hc13 with rfl | h3n
      · exact hturn_bad' i₂ (γ.next i₂) (γ.next (γ.next i₂)) rfl rfl
          ⟨k + 3, h21, by rw [zmod6_add_three_four]; exact h3⟩
      · rcases hc23 with h32' | h23'
        · have hi23 : i₂ = i₃ := by
            have := congrArg γ.prev h3n; rwa [γ.prev_next, γ.prev_next] at this
          subst hi23
          have hu0 : u (k + 2) = 0 := by
            have := congrArg (· - γ.v i₂) h23; simpa using this.symm
          exact u_ne_zero _ hu0
        · exact hturn_bad' i₃ i₂ (γ.next i₂) h23' rfl
            ⟨k + 5, h32, by rw [zmod6_add_five_four]; exact h21⟩
  -- Key sector validity for `newDir` on EVERY sector `(p, k)` inside `Tri n`:
  have hvalid_sec : ∀ (p : Vtx) (k : ZMod 6),
      p ∈ Tri n → p + u k ∈ Tri n → p + u (k + 1) ∈ Tri n →
      ValidSector k (newDir p k) (newDir (p + u k) (k + 2)) (newDir p (k + 1)) := by
    intro p k hp hpk hpk1
    have hrot1 : ∀ (a : Vtx) (m : ZMod 6) (e1 e2 e3 : PuzzleLabel),
        ValidSector (m + 2) e2 e3 e1 → ValidSector m e1 e2 e3 :=
      fun _ => validSector_rot1
    have hrot2 : ∀ (a : Vtx) (m : ZMod 6) (e1 e2 e3 : PuzzleLabel),
        ValidSector (m + 4) e3 e1 e2 → ValidSector m e1 e2 e3 :=
      fun _ => validSector_rot2
    -- Helper when `p = γ.v i` and the other two vertices are NOT on `γ`:
    have hone : ∀ (i : Fin L) (m : ZMod 6),
        (∀ j, γ.v j ≠ γ.v i + u m) → (∀ j, γ.v j ≠ γ.v i + u (m + 1)) →
        ValidSector m (newDir (γ.v i) m) (newDir (γ.v i + u m) (m + 2)) (newDir (γ.v i) (m + 1)) := by
      intro i m hno1 hno2
      have hm1 : m ≠ γ.d i := fun h => hno1 (γ.next i) (by rw [γ.v_next i, h])
      have hm2 : m ≠ γ.d (γ.prev i) + 3 := fun h => hno1 (γ.prev i) (by rw [γ.v_prev_eq i, h])
      have hm3 : m + 1 ≠ γ.d i := fun h => hno2 (γ.next i) (by rw [γ.v_next i, h])
      have hm4 : m + 1 ≠ γ.d (γ.prev i) + 3 := fun h => hno2 (γ.prev i) (by rw [γ.v_prev_eq i, h])
      have hmid : γ.v i + u m + u (m + 2) = γ.v i + u (m + 1) := by
        rw [add_assoc]
        have hu : u m + u (m + 2) = u (m + 1) := by
          rcases direction_cases m with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hu]
      rw [hnew_at i m, hnew_at i (m + 1), hnew_off hno1 (by rw [hmid]; exact hno2)]
      simp only [hm1, hm2, hm3, hm4, ite_false]
      have hsec : ValidSector m (P.edgeDir (γ.v i) m) (P.edgeDir (γ.v i + u m) (m + 2))
          (P.edgeDir (γ.v i) (m + 1)) := by
        have := P.localValid_of_inner (γ.mem_inner i) m
        simpa [Puzzle.outerDir] using this
      exact local_breathe_one_vtx (γ.localValidEdges i) (γ.localIn i) (γ.localOut i)
        (γ.isGentleTurn i) hsec hm1 hm2 hm3 hm4
    -- Helper when `p = γ.v i`, `p + u m = γ.v (γ.next i)` (so `m = γ.d i`), and 3rd vertex off `γ`:
    have htwo_fwd : ∀ (i : Fin L),
        ValidSector (γ.d i) (newDir (γ.v i) (γ.d i))
          (newDir (γ.v (γ.next i)) (γ.d i + 2))
          (newDir (γ.v i) (γ.d i + 1)) := by
      intro i
      set d := γ.d i
      set j := γ.next i
      have hvj : γ.v j = γ.v i + u d := γ.v_next i
      have hno3 : ∀ l, γ.v l ≠ γ.v i + u (d + 1) := fun l hl =>
        hno_tri_all (γ.v i) d ⟨⟨i, rfl⟩, ⟨j, hvj⟩, ⟨l, hl⟩⟩
      have hd1_ne1 : d + 1 ≠ d := zmod6_add_one_ne_self d
      have hd1_ne2 : d + 1 ≠ γ.d (γ.prev i) + 3 := fun h =>
        hno3 (γ.prev i) (by rw [γ.v_prev_eq i, h])
      have hd2_ne1 : d + 2 ≠ γ.d j := fun h =>
        hno3 (γ.next j) (by rw [γ.v_next j, ← h, hvj, add_assoc, u_add_u_two])
      have hd2_ne2 : d + 2 ≠ γ.d (γ.prev j) + 3 := by
        rw [γ.prev_next]; exact zmod6_add_two_ne_add_three d
      rw [hnew_at i d, hnew_at i (d + 1), hnew_at j (d + 2)]
      simp only [d, ite_true, zmod6_add_one_ne_self, hd1_ne2, hd2_ne1, hd2_ne2, ite_false]
      have hsh : P.edgeDir (γ.v i) d = P.edgeDir (γ.v j) (d + 3) := by rw [hvj, P.edgeDir_rev]
      have hs1 : ValidSector d (P.edgeDir (γ.v i) d) (P.edgeDir (γ.v j) (d + 2))
          (P.edgeDir (γ.v i) (d + 1)) := by
        have := P.localValid_of_inner (γ.mem_inner i) d
        simpa [Puzzle.outerDir, hvj] using this
      have hs2 : ValidSector (d - 1) (P.edgeDir (γ.v i) (d - 1)) (P.edgeDir (γ.v j) (d + 4))
          (P.edgeDir (γ.v i) d) := by
        have h := P.localValid_of_inner (γ.mem_inner i) (d - 1)
        have h1 : (d - 1 : ZMod 6) + 1 = d := by ring
        have h2 : P.outerDir (γ.v i) (d - 1) = P.edgeDir (γ.v j) (d + 4) := by
          simp only [Puzzle.outerDir, hvj]
          have hdm : (d - 1 : ZMod 6) + 2 = d + 1 := by ring
          rw [hdm, ← P.edgeDir_rev]
          have hd4 : (d + 1 : ZMod 6) + 3 = d + 4 := by ring
          rw [add_assoc, u_sub_one_add_add_one, hd4]
        rw [h1, h2] at h; exact h
      have hres := local_breathe_two_vtx (γ.localValidEdges i) (γ.localValidEdges j) hsh hs1 hs2
        (γ.localIn i) (γ.localOut i) (γ.isGentleTurn i)
        (by have := γ.localIn j; rwa [γ.prev_next] at this)
        (γ.localOut j) (by have := γ.isGentleTurn j; rwa [γ.prev_next] at this)
      simpa only [kn, d, j, γ.prev_next] using hres.1
    -- Helper when `p = γ.v i`, `p + u (m + 1) = γ.v (γ.next i)` (so `m = γ.d i - 1`):
    have htwo_bwd : ∀ (i : Fin L),
        ValidSector (γ.d i - 1) (newDir (γ.v i) (γ.d i - 1))
          (newDir (γ.v i + u (γ.d i - 1)) (γ.d i + 1))
          (newDir (γ.v i) (γ.d i)) := by
      intro i
      set d := γ.d i
      set j := γ.next i
      have hvj : γ.v j = γ.v i + u d := γ.v_next i
      have hno3 : ∀ l, γ.v l ≠ γ.v i + u (d - 1) := fun l hl => by
        have h' : γ.v i + u ((d - 1) + 1) = γ.v j := by
          have : (d - 1 : ZMod 6) + 1 = d := by ring
          rw [this]; exact hvj.symm
        exact hno_tri_all (γ.v i) (d - 1) ⟨⟨i, rfl⟩, ⟨l, hl⟩, ⟨j, h'.symm⟩⟩
      have hdm_ne2 : d - 1 ≠ γ.d (γ.prev i) + 3 := fun h =>
        hno3 (γ.prev i) (by rw [γ.v_prev_eq i, h])
      have hmid_rev : newDir (γ.v i + u (d - 1)) (d + 1) = newDir (γ.v j) (d + 4) := by
        rw [← hnew_rev (γ.v i + u (d - 1)) (d + 1)]
        have hd4 : (d + 1 : ZMod 6) + 3 = d + 4 := by ring
        rw [add_assoc, u_sub_one_add_add_one, ← hvj, hd4]
      have hd4_ne1 : d + 4 ≠ γ.d j := fun h =>
        hno3 (γ.next j) (by rw [γ.v_next j, ← h, hvj, add_assoc, u_add_u_four])
      have hd4_ne2 : d + 4 ≠ γ.d (γ.prev j) + 3 := by
        rw [γ.prev_next]; exact zmod6_add_four_ne_add_three d
      rw [hmid_rev, hnew_at i d, hnew_at i (d - 1), hnew_at j (d + 4)]
      simp only [d, ite_true, zmod6_sub_one_ne_self, hdm_ne2, hd4_ne1, hd4_ne2, ite_false]
      have hsh : P.edgeDir (γ.v i) d = P.edgeDir (γ.v j) (d + 3) := by rw [hvj, P.edgeDir_rev]
      have hs1 : ValidSector d (P.edgeDir (γ.v i) d) (P.edgeDir (γ.v j) (d + 2))
          (P.edgeDir (γ.v i) (d + 1)) := by
        have := P.localValid_of_inner (γ.mem_inner i) d
        simpa [Puzzle.outerDir, hvj] using this
      have hs2 : ValidSector (d - 1) (P.edgeDir (γ.v i) (d - 1)) (P.edgeDir (γ.v j) (d + 4))
          (P.edgeDir (γ.v i) d) := by
        have h := P.localValid_of_inner (γ.mem_inner i) (d - 1)
        have h1 : (d - 1 : ZMod 6) + 1 = d := by ring
        have h2 : P.outerDir (γ.v i) (d - 1) = P.edgeDir (γ.v j) (d + 4) := by
          simp only [Puzzle.outerDir, hvj]
          have hdm : (d - 1 : ZMod 6) + 2 = d + 1 := by ring
          rw [hdm, ← P.edgeDir_rev]
          have hd4 : (d + 1 : ZMod 6) + 3 = d + 4 := by ring
          rw [add_assoc, u_sub_one_add_add_one, hd4]
        rw [h1, h2] at h; exact h
      have hres := local_breathe_two_vtx (γ.localValidEdges i) (γ.localValidEdges j) hsh hs1 hs2
        (γ.localIn i) (γ.localOut i) (γ.isGentleTurn i)
        (by have := γ.localIn j; rwa [γ.prev_next] at this)
        (γ.localOut j) (by have := γ.isGentleTurn j; rwa [γ.prev_next] at this)
      simpa only [kn, d, j, γ.prev_next] using hres.2
    -- Now case-split on which of the 3 vertices `{p, p + u k, p + u (k + 1)}` lie on `γ`.
    by_cases h1 : ∃ i, γ.v i = p
    · obtain ⟨i, rfl⟩ := h1
      by_cases h2 : ∃ j, γ.v j = γ.v i + u k
      · obtain ⟨j, hj⟩ := h2
        rcases hchord i j k hj with rfl | hi_eq
        · have hkd : k = γ.d i := u_eq_u_iff.mp (add_left_cancel (hj.symm.trans (γ.v_next i)))
          rw [hkd, ← γ.v_next i]; exact htwo_fwd i
        · subst hi_eq
          have hkd : k = γ.d j + 3 := by
            rw [γ.v_next j] at hj
            have hu : u (γ.d j) + u k = 0 := by
              have := congrArg (· - γ.v j) (by rw [← add_assoc]; exact hj : γ.v j = γ.v j + (u (γ.d j) + u k))
              simpa using this.symm
            exact u_add_eq_zero_iff.mp hu
          -- Rotate so `γ.v j` is the apex (sector `γ.d j - 1` at `γ.v j`).
          apply hrot1 (γ.v j) k
          have hm : k + 2 = γ.d j - 1 := by
            rw [hkd]; exact (by decide : ∀ x : ZMod 6, x + 3 + 2 = x - 1) (γ.d j)
          have he1 : newDir (γ.v (γ.next j)) k = newDir (γ.v j) (γ.d j) := by
            rw [← hnew_rev (γ.v (γ.next j)) k, ← hj, hkd, zmod6_add_three_twice]
          have he2 : newDir (γ.v (γ.next j) + u k) (k + 2) = newDir (γ.v j) (γ.d j - 1) := by
            rw [← hj, hm]
          have he3 : newDir (γ.v (γ.next j)) (k + 1) =
              newDir (γ.v j + u (γ.d j - 1)) (γ.d j + 1) := by
            rw [← hnew_rev (γ.v j + u (γ.d j - 1)) (γ.d j + 1)]
            have h4 : (γ.d j + 1 : ZMod 6) + 3 = k + 1 := by rw [hkd]; ring
            rw [add_assoc, u_sub_one_add_add_one, ← γ.v_next j, h4]
          rw [he2, he3, he1, hm]; exact htwo_bwd j
      · push Not at h2
        by_cases h3 : ∃ j, γ.v j = γ.v i + u (k + 1)
        · obtain ⟨j, hj⟩ := h3
          rcases hchord i j (k + 1) hj with rfl | hi_eq
          · have hkd : k = γ.d i - 1 := by
              have : k + 1 = γ.d i := u_eq_u_iff.mp (add_left_cancel (hj.symm.trans (γ.v_next i)))
              rw [← this]; ring
            have hk2 : k + 2 = γ.d i + 1 := by rw [hkd]; ring
            have hk1 : k + 1 = γ.d i := by rw [hkd]; ring
            rw [hk2, hk1, hkd]; exact htwo_bwd i
          · subst hi_eq
            have hkd : k + 1 = γ.d j + 3 := by
              rw [γ.v_next j] at hj
              have hu : u (γ.d j) + u (k + 1) = 0 := by
                have := congrArg (· - γ.v j) (by rw [← add_assoc]; exact hj : γ.v j = γ.v j + (u (γ.d j) + u (k + 1)))
                simpa using this.symm
              exact u_add_eq_zero_iff.mp hu
            have hk_eq : k = γ.d j + 2 := by
              have := congrArg (· - 1) hkd; ring_nf at this ⊢; exact this
            apply hrot2 (γ.v j) k
            have hm : k + 4 = γ.d j := by
              rw [hk_eq]; exact (by decide : ∀ x : ZMod 6, x + 2 + 4 = x) (γ.d j)
            have he3 : newDir (γ.v (γ.next j)) (k + 1) = newDir (γ.v j) (γ.d j) := by
              rw [← hnew_rev (γ.v (γ.next j)) (k + 1), ← hj, hkd, zmod6_add_three_twice]
            have he1 : newDir (γ.v (γ.next j)) k = newDir (γ.v (γ.next j)) (γ.d j + 2) := by
              rw [hk_eq]
            have he2 : newDir (γ.v (γ.next j) + u k) (k + 2) = newDir (γ.v j) (γ.d j + 1) := by
              rw [← hnew_rev (γ.v (γ.next j) + u k) (k + 2)]
              have hmid : γ.v (γ.next j) + u k + u (k + 2) = γ.v j := by
                rw [add_assoc, u_add_u_two, ← hj]
              have hk5 : (k + 2 : ZMod 6) + 3 = γ.d j + 1 := by
                rw [hk_eq]; exact (by decide : ∀ x : ZMod 6, x + 2 + 2 + 3 = x + 1) (γ.d j)
              rw [hmid, hk5]
            rw [he3, he1, he2, hm]; exact htwo_fwd j
        · push Not at h3
          exact hone i k h2 h3
    · push Not at h1
      by_cases h2 : ∃ j, γ.v j = p + u k
      · obtain ⟨j, hj⟩ := h2
        by_cases h3 : ∃ l, γ.v l = p + u (k + 1)
        · obtain ⟨l, hl⟩ := h3
          have hjl : γ.v l = γ.v j + u (k + 2) := by
            rw [hj, hl, add_assoc, u_add_u_two]
          rcases hchord j l (k + 2) hjl with rfl | hj_eq
          · have hkd : k + 2 = γ.d j := u_eq_u_iff.mp (add_left_cancel (hjl.symm.trans (γ.v_next j)))
            apply hrot1 p k
            have he1 : newDir p k = newDir (γ.v j) (γ.d j + 1) := by
              rw [← hnew_rev p k, ← hj]
              have : k + 3 = γ.d j + 1 := by rw [← hkd]; ring
              rw [this]
            have he2 : newDir (p + u k) (k + 2) = newDir (γ.v j) (γ.d j) := by rw [← hj, hkd]
            have he3 : newDir p (k + 1) = newDir (γ.v (γ.next j)) (γ.d j + 2) := by
              rw [← hnew_rev p (k + 1), ← hl]
              have : (k + 1 : ZMod 6) + 3 = γ.d j + 2 := by rw [← hkd]; ring
              rw [this]
            rw [he2, he3, he1, hkd]; exact htwo_fwd j
          · subst hj_eq
            have hkd : k + 2 = γ.d l + 3 := by
              rw [γ.v_next l] at hjl
              have hu : u (γ.d l) + u (k + 2) = 0 := by
                have := congrArg (· - γ.v l) (by rw [← add_assoc]; exact hjl : γ.v l = γ.v l + (u (γ.d l) + u (k + 2)))
                simpa using this.symm
              exact u_add_eq_zero_iff.mp hu
            have hk_eq : k = γ.d l + 1 := by
              have := congrArg (· - 2) hkd; ring_nf at this ⊢; exact this
            apply hrot2 p k
            have hm : k + 4 = γ.d l - 1 := by
              rw [hk_eq]; exact (by decide : ∀ x : ZMod 6, x + 1 + 4 = x - 1) (γ.d l)
            have he3 : newDir p (k + 1) = newDir (γ.v l) (γ.d l - 1) := by
              rw [← hnew_rev p (k + 1), ← hl]
              have : (k + 1 : ZMod 6) + 3 = γ.d l - 1 := by rw [← hm]; ring
              rw [this]
            have he1 : newDir p k = newDir (γ.v l + u (γ.d l - 1)) (γ.d l + 1) := by
              have hp_eq : p = γ.v l + u (γ.d l - 1) := by
                rw [hl, add_assoc]
                have hu : u (k + 1) + u (γ.d l - 1) = 0 := by
                  rw [← hm]; exact u_add_eq_zero_iff.mpr (by ring)
                rw [hu, add_zero]
              rw [← hp_eq, hk_eq]
            have he2 : newDir (p + u k) (k + 2) = newDir (γ.v l) (γ.d l) := by
              rw [← hnew_rev (p + u k) (k + 2)]
              have hmid : p + u k + u (k + 2) = γ.v l := by
                rw [add_assoc, u_add_u_two, hl]
              have hk5 : (k + 2 : ZMod 6) + 3 = γ.d l := by
                rw [hkd, zmod6_add_three_twice]
              rw [hmid, hk5]
            rw [he3, he1, he2, hm]; exact htwo_bwd l
        · push Not at h3
          -- Only `p + u k = γ.v j` is on `γ`: rotate to apex `γ.v j` with direction `k + 2`.
          apply hrot1 p k
          have hp_eq : p = γ.v j + u (k + 3) := by rw [hj, add_u_add_u_three]
          have hno_a : ∀ l, γ.v l ≠ γ.v j + u (k + 2) := fun l hl => by
            apply h3 l; rw [hl, hj, add_assoc, u_add_u_two]
          have hno_b : ∀ l, γ.v l ≠ γ.v j + u (k + 2 + 1) := fun l hl =>
            h1 l (by rw [hl, hp_eq]; congr 2; ring)
          have he2 : newDir (p + u k) (k + 2) = newDir (γ.v j) (k + 2) := by rw [← hj]
          have he3 : newDir p (k + 1) = newDir (γ.v j + u (k + 2)) (k + 2 + 2) := by
            rw [← hnew_rev p (k + 1)]
            have hmid : p + u (k + 1) = γ.v j + u (k + 2) := by
              rw [hj, add_assoc, u_add_u_two]
            have hk4 : (k + 1 : ZMod 6) + 3 = k + 2 + 2 := by ring
            rw [hmid, hk4]
          have he1 : newDir p k = newDir (γ.v j) (k + 2 + 1) := by
            rw [← hnew_rev p k, ← hj]; congr 1; ring
          rw [he2, he3, he1]
          exact hone j (k + 2) hno_a hno_b
      · push Not at h2
        by_cases h3 : ∃ l, γ.v l = p + u (k + 1)
        · obtain ⟨l, hl⟩ := h3
          -- Only `p + u (k + 1) = γ.v l` is on `γ`: rotate to apex `γ.v l` with direction `k + 4`.
          apply hrot2 p k
          have hp_eq : p = γ.v l + u (k + 4) := by
            rw [hl, add_assoc]
            have hu : u (k + 1) + u (k + 4) = 0 := u_add_eq_zero_iff.mpr (by ring)
            rw [hu, add_zero]
          have hno_a : ∀ j, γ.v j ≠ γ.v l + u (k + 4) := fun j hj => h1 j (hj.trans hp_eq.symm)
          have hno_b : ∀ j, γ.v j ≠ γ.v l + u (k + 4 + 1) := fun j hj => by
            apply h2 j; rw [hj, hl, add_assoc, u_add_one_add_five]
          have he3 : newDir p (k + 1) = newDir (γ.v l) (k + 4) := by
            rw [← hnew_rev p (k + 1), ← hl]; congr 1; ring
          have he1 : newDir p k = newDir (γ.v l + u (k + 4)) (k + 4 + 2) := by
            rw [← hp_eq]; congr 1; exact (by decide : ∀ x : ZMod 6, x = x + 4 + 2) k
          have he2 : newDir (p + u k) (k + 2) = newDir (γ.v l) (k + 4 + 1) := by
            rw [← hnew_rev (p + u k) (k + 2)]
            have hmid : p + u k + u (k + 2) = γ.v l := by
              rw [add_assoc, u_add_u_two, hl]
            have hk5 : (k + 2 : ZMod 6) + 3 = k + 4 + 1 := by ring
            rw [hmid, hk5]
          rw [he3, he1, he2]
          exact hone l (k + 4) hno_a hno_b
        · push Not at h3
          have hmid : p + u k + u (k + 2) = p + u (k + 1) := by
            rw [add_assoc, u_add_u_two]
          rw [hnew_off h1 h2, hnew_off h2 (by rw [hmid]; exact h3), hnew_off h1 h3]
          have := P.validSector hp hpk hpk1
          simpa [Puzzle.outerDir] using this
  -- Build the breathed puzzle `Q`.
  let Q : Puzzle n I J K := {
    edge := fun p d => if EdgeIn n p d then newDir p (dirZMod d) else .zero
    off_tri := fun p d h => by simp [h]
    valid_up := fun j i hji hin => by
      have hp : ((j : ℤ), (i : ℤ)) ∈ Tri n := ⟨Nat.cast_nonneg _, by omega, by omega⟩
      have h0 : ((j : ℤ), (i : ℤ)) + u 0 ∈ Tri n := by
        simp [Tri, u_zero]; omega
      have h1 : ((j : ℤ), (i : ℤ)) + u 1 ∈ Tri n := by
        simp [Tri, u_one]; omega
      have he0 : EdgeIn n ((j : ℤ), (i : ℤ)) 0 := ⟨hp, h0⟩
      have he1 : EdgeIn n ((j : ℤ), (i : ℤ)) 1 := ⟨hp, h1⟩
      have he2 : EdgeIn n ((j : ℤ), ((i + 1 : ℕ) : ℤ)) 2 := by
        rw [edgeIn_two_iff]; omega
      simp only [he0, he1, he2, ite_true]
      have hvs := hvalid_sec ((j : ℤ), (i : ℤ)) 0 hp h0 h1
      have hup : ((j : ℤ), (i : ℤ)) + u 0 = ((j : ℤ), ((i + 1 : ℕ) : ℤ)) := by
        ext <;> simp [u_zero]
      simpa [ValidSector, dirZMod, hup] using hvs
    valid_down := fun j i hji hin => by
      have hp : ((j : ℤ), (i : ℤ)) ∈ Tri n := ⟨Nat.cast_nonneg _, by omega, by omega⟩
      have h1 : ((j : ℤ), (i : ℤ)) + u 1 ∈ Tri n := by
        simp [Tri, u_one]; omega
      have h2 : ((j : ℤ), (i : ℤ)) + u 2 ∈ Tri n := by
        simp [Tri, u_two]; omega
      have he2 : EdgeIn n ((j : ℤ), (i : ℤ)) 2 := ⟨hp, h2⟩
      have he1 : EdgeIn n ((j : ℤ), (i : ℤ)) 1 := ⟨hp, h1⟩
      have he0 : EdgeIn n (((j + 1 : ℕ) : ℤ), (i : ℤ)) 0 := by
        rw [edgeIn_zero_iff]; omega
      simp only [he0, he1, he2, ite_true]
      have hvs := hvalid_sec ((j : ℤ), (i : ℤ)) 1 hp h1 h2
      have hmid : newDir (((j : ℤ), (i : ℤ)) + u 1) 3 = newDir (((j + 1 : ℕ) : ℤ), (i : ℤ)) 0 := by
        rw [← hnew_rev (((j + 1 : ℕ) : ℤ), (i : ℤ)) 0]
        have hu : (((j + 1 : ℕ) : ℤ), (i : ℤ)) + u 0 = ((j : ℤ), (i : ℤ)) + u 1 := by
          ext <;> (simp [u_zero, u_one]; try omega)
        rw [hu]; rfl
      have h12 : (1 : ZMod 6) + 2 = 3 := by decide
      have h11 : (1 : ZMod 6) + 1 = 2 := by decide
      rw [h12, h11, hmid] at hvs
      simpa [ValidSector, dirZMod] using hvs
    left_bdry := fun i hi => by
      have he : EdgeIn n (0, (i : ℤ)) 0 := by rw [edgeIn_zero_iff]; omega
      have h1 : ∀ l, γ.v l ≠ (0, (i : ℤ)) := fun l hl => by
        have := γ.mem_inner l; rw [hl] at this; exact absurd this.1 (lt_irrefl 0)
      have h2 : ∀ l, γ.v l ≠ (0, (i : ℤ)) + u 0 := fun l hl => by
        have := γ.mem_inner l; rw [hl] at this; simp [TriGrid.Inner, u_zero] at this
      simp only [he, ite_true, dirZMod, hnew_off h1 h2]
      exact P.left_bdry i hi
    bottom_bdry := fun j hj => by
      have he : EdgeIn n ((j : ℤ), (n : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
      have h1 : ∀ l, γ.v l ≠ ((j : ℤ), (n : ℤ)) := fun l hl => by
        have := γ.mem_inner l; rw [hl] at this; exact absurd this.2.2 (lt_irrefl _)
      have h2 : ∀ l, γ.v l ≠ ((j : ℤ), (n : ℤ)) + u 2 := fun l hl => by
        have := γ.mem_inner l; rw [hl] at this; simp [TriGrid.Inner, u_two] at this
      simp only [he, ite_true, dirZMod, hnew_off h1 h2]
      exact P.bottom_bdry j hj
    diag_bdry := fun i hi => by
      have he : EdgeIn n ((i : ℤ), (i : ℤ)) 1 := by rw [edgeIn_one_iff]; omega
      have h1 : ∀ l, γ.v l ≠ ((i : ℤ), (i : ℤ)) := fun l hl => by
        have := γ.mem_inner l; rw [hl] at this; exact absurd this.2.1 (lt_irrefl _)
      have h2 : ∀ l, γ.v l ≠ ((i : ℤ), (i : ℤ)) + u 1 := fun l hl => by
        have := γ.mem_inner l; rw [hl] at this; simp [TriGrid.Inner, u_one] at this
      simp only [he, ite_true, dirZMod, hnew_off h1 h2]
      exact P.diag_bdry i hi
  }
  -- Finally, prove `Q ≠ P` by checking the normal-line edge at `i₀ = ⟨0, γ.pos⟩`.
  refine ⟨Q, ?_⟩
  intro hQP
  let i₀ : Fin L := ⟨0, γ.pos⟩
  have hspec := local_normalDir_spec (γ.localValidEdges i₀) (γ.localIn i₀) (γ.localOut i₀)
    (γ.isGentleTurn i₀)
  have hP_one : P.edgeDir (γ.v i₀) (γ.kn i₀) = .one := hspec.2.2.1
  have hQ_eq : Q.edgeDir (γ.v i₀) (γ.kn i₀) = newDir (γ.v i₀) (γ.kn i₀) := by
    have hin := γ.mem_inner i₀
    have hp : γ.v i₀ ∈ Tri n := inner_subset_tri hin
    have hq : γ.v i₀ + u (γ.kn i₀) ∈ Tri n := inner_add_u_mem_tri hin (γ.kn i₀)
    rcases direction_cases (γ.kn i₀) with hk | hk | hk | hk | hk | hk
    · rw [hk]; change (if EdgeIn n (γ.v i₀) 0 then newDir (γ.v i₀) 0 else .zero) = _
      have he : EdgeIn n (γ.v i₀) 0 := ⟨hp, by simpa [hk, dirZMod] using hq⟩
      simp [he]
    · rw [hk]; change (if EdgeIn n (γ.v i₀) 1 then newDir (γ.v i₀) 1 else .zero) = _
      have he : EdgeIn n (γ.v i₀) 1 := ⟨hp, by simpa [hk, dirZMod] using hq⟩
      simp [he]
    · rw [hk]; change (if EdgeIn n (γ.v i₀) 2 then newDir (γ.v i₀) 2 else .zero) = _
      have he : EdgeIn n (γ.v i₀) 2 := ⟨hp, by simpa [hk, dirZMod] using hq⟩
      simp [he]
    · rw [hk]; change (if EdgeIn n (γ.v i₀ + u 3) 0 then newDir (γ.v i₀ + u 3) 0 else .zero) = _
      have h30 : (3 : ZMod 6) + 3 = 0 := by decide
      have he : EdgeIn n (γ.v i₀ + u 3) 0 := ⟨by simpa [hk] using hq, by
        change γ.v i₀ + u 3 + u 0 ∈ Tri n
        rw [← h30, add_u_add_u_three]; exact hp⟩
      simp only [he, ite_true]
      rw [← h30]; exact hnew_rev (γ.v i₀) 3
    · rw [hk]; change (if EdgeIn n (γ.v i₀ + u 4) 1 then newDir (γ.v i₀ + u 4) 1 else .zero) = _
      have h41 : (4 : ZMod 6) + 3 = 1 := by decide
      have he : EdgeIn n (γ.v i₀ + u 4) 1 := ⟨by simpa [hk] using hq, by
        change γ.v i₀ + u 4 + u 1 ∈ Tri n
        rw [← h41, add_u_add_u_three]; exact hp⟩
      simp only [he, ite_true]
      rw [← h41]; exact hnew_rev (γ.v i₀) 4
    · rw [hk]; change (if EdgeIn n (γ.v i₀ + u 5) 2 then newDir (γ.v i₀ + u 5) 2 else .zero) = _
      have h52 : (5 : ZMod 6) + 3 = 2 := by decide
      have he : EdgeIn n (γ.v i₀ + u 5) 2 := ⟨by simpa [hk] using hq, by
        change γ.v i₀ + u 5 + u 2 ∈ Tri n
        rw [← h52, add_u_add_u_three]; exact hp⟩
      simp only [he, ite_true]
      rw [← h52]; exact hnew_rev (γ.v i₀) 5
  have hQ_zero : newDir (γ.v i₀) (γ.kn i₀) = .zero := by
    rcases hspec with ⟨_, _, _, _, hne1, hne2, _, _⟩
    rw [hnew_at i₀ (γ.kn i₀)]
    simp only [kn, hne1, hne2, ite_false, breatheRadial, ite_true]
  rw [hQP] at hQ_eq
  rw [hP_one, hQ_zero] at hQ_eq
  exact absurd hQ_eq (by decide)

end GentleCycle

/-- **KTW Theorem 7 (`arXiv:math/0107011v2`, §4.2, p. 19):**
Every rigid puzzle has no gentle loops. -/
theorem Puzzle.no_gentle_loop_of_rigid {n : ℕ} {I J K : Finset ℕ}
    {P : Puzzle n I J K} (hrig : P.IsRigid) : ¬ P.HasGentleLoop := by
  intro hloop
  classical
  have hex : ∃ L, Nonempty (GentleCycle P L) := GentleCycle.exists_of_hasGentleLoop hloop
  let Lmin := Nat.find hex
  obtain ⟨γ⟩ := Nat.find_spec hex
  have hmin : ∀ L', Nonempty (GentleCycle P L') → Lmin ≤ L' := fun L' h => Nat.find_min' hex h
  obtain ⟨Q, hne⟩ := γ.exists_ne_of_chordless (γ.injective_of_min hmin) (γ.chordless_of_min hmin)
  exact hne (hrig Q)

/-- **KTW Theorems 6 and 7 (`arXiv:math/0107011v2`, §4, pp. 17 and 19):**
A puzzle `P : Puzzle n I J K` with `#I = #J = #K = k` is rigid if and only if
it has no gentle loops. -/
theorem Puzzle.isRigid_iff_no_gentle_loop {n k : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range n) (hJ : J ⊆ range n) (hK : K ⊆ range n)
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (P : Puzzle n I J K) :
    P.IsRigid ↔ ¬ P.HasGentleLoop :=
  ⟨P.no_gentle_loop_of_rigid, P.rigid_of_no_gentle_loop hI hJ hK hcI hcJ hcK⟩

/-! ### 3. Scaling invariance of absence of gentle loops (KTW §5 Lemma 8 & §6.1) -/

/-- Scale a `ConvexHive k α β γ` by `p : ℕ` (matching row lengths scaled by `p`). -/
def ConvexHive.scale {k : ℕ} {α β γ α' β' γ' : YoungDiagram}
    (p : ℕ) (hα : ∀ i, α'.rowLen i = p * α.rowLen i)
    (hβ : ∀ i, β'.rowLen i = p * β.rowLen i)
    (hγ : ∀ i, γ'.rowLen i = p * γ.rowLen i)
    (g : ConvexHive k α β γ) : ConvexHive k α' β' γ' :=
  ⟨fun v => (p : ℤ) * g.1 v,
   fun v d hr => by
     have h := g.2.1 v d hr
     have hs : slack (fun w => (p : ℤ) * g.1 w) v d = (p : ℤ) * slack g.1 v d := by
       simp [slack]; ring
     rw [hs]
     exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg p) h,
   { off_tri := fun v hv => by rw [g.2.2.off_tri v hv, mul_zero]
     left := fun i hi => by
       rw [g.2.2.left i hi, Finset.mul_sum]
       refine Finset.sum_congr rfl fun t _ => ?_
       simp [hβ]
     diag := fun i hi => by
       rw [g.2.2.diag i hi, Finset.mul_sum]
       refine Finset.sum_congr rfl fun t _ => ?_
       simp [hγ]
     bottom := fun j hj => by
       rw [g.2.2.bottom j hj, mul_add, Finset.mul_sum, Finset.mul_sum]
       congr 1
       · refine Finset.sum_congr rfl fun t _ => by simp [hβ]
       · refine Finset.sum_congr rfl fun t _ => by simp [hα] }⟩

/-- Scaling `r` by `p` preserves `Tri` membership: `r ∈ Tri m → (p * r.1, p * r.2) ∈ Tri (p * m)`. -/
private lemma smul_mem_tri {m p : ℕ} {r : Vtx} (hr : r ∈ Tri m) :
    ((p : ℤ) * r.1, (p : ℤ) * r.2) ∈ Tri (p * m) := by
  rcases hr with ⟨h1, h2, h3⟩
  have hp0 : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
  refine ⟨mul_nonneg hp0 h1, mul_le_mul_of_nonneg_left h2 hp0, ?_⟩
  push_cast
  exact mul_le_mul_of_nonneg_left h3 hp0

/-- Scaling `(q, r) ↦ (q, p • r)` preserves `InRegion`. -/
lemma inRegion_scale_mul {k m p : ℕ} {g : Vtx → ℤ} {q r : Vtx}
    (h : InRegion k m g q r) :
    InRegion k (p * m) (fun v => (p : ℤ) * g v) q ((p : ℤ) * r.1, (p : ℤ) * r.2) := by
  refine ⟨h.1, smul_mem_tri h.2.1, fun q' hq' => ?_⟩
  have hle := h.2.2 q' hq'
  have hp0 : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
  have hl1 : legendrePair ((p : ℤ) * r.1, (p : ℤ) * r.2) q = (p : ℤ) * legendrePair r q := by
    simp [legendrePair]; ring
  have hl2 : legendrePair ((p : ℤ) * r.1, (p : ℤ) * r.2) q' = (p : ℤ) * legendrePair r q' := by
    simp [legendrePair]; ring
  rw [hl1, hl2]
  have := mul_le_mul_of_nonneg_left hle hp0
  linarith

/-- Auxiliary helper: `InRegion` at `(q₁, r)` and `(q₁, r + w₀)` implies `InRegion` for `p • g`
at `(q₁, p • r + w₀)` when `1 ≤ p`. -/
lemma inRegion_scale_step {k m p : ℕ} (hp : 0 < p) {g : Vtx → ℤ}
    {r q₁ w₀ : Vtx}
    (h0 : InRegion k m g q₁ r)
    (h1 : InRegion k m g q₁ (r + w₀))
    (hr' : ((p : ℤ) * r.1, (p : ℤ) * r.2) + w₀ ∈ Tri (p * m)) :
    InRegion k (p * m) (fun v => (p : ℤ) * g v) q₁ (((p : ℤ) * r.1, (p : ℤ) * r.2) + w₀) := by
  refine ⟨h0.1, hr', fun q' hq' => ?_⟩
  have ha := h0.2.2 q' hq'
  have hb := h1.2.2 q' hq'
  have hp1 : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
  have hl : ∀ v : Vtx,
      legendrePair (((p : ℤ) * r.1, (p : ℤ) * r.2) + w₀) v =
        ((p : ℤ) - 1) * legendrePair r v + legendrePair (r + w₀) v := by
    intro v; simp [legendrePair]; ring
  rw [hl q₁, hl q']
  have hmul := mul_le_mul_of_nonneg_left ha hp1
  linarith

/-- On a `.ten` edge `(v, k)` of a puzzle `P`, the adjacent edge `(v, k + 1)` has label `.one`
and `w1Dir k .ten = u (k + 1)`. -/
private lemma validSector_ten_next_one :
    ∀ (k : ZMod 6) (ob ec : PuzzleLabel), ValidSector k .ten ob ec → ec = .one := by
  decide

private lemma w1Dir_ten (k : ZMod 6) : w1Dir k .ten = u (k + 1) := by
  revert k; decide

private lemma w1Dir_one (k : ZMod 6) : w1Dir k .one = u k := by
  revert k; decide

private lemma w1Dir_zero (k : ZMod 6) : w1Dir k .zero = 0 := by
  revert k; decide

private lemma w0Dir_zero (k : ZMod 6) : w0Dir k .zero = u k := by
  simp [w0Dir, w1Dir_zero]

private lemma w0Dir_one (k : ZMod 6) : w0Dir k .one = 0 := by
  simp [w0Dir, w1Dir_one]

/-- If any two `.one` edges of a valid star are equal or opposite, then every gentle turn
`(ki, ko)` at the star goes straight along a `.zero` edge, that is, `ko = ki` and the label of `ko`
is `.zero`. In the scaled puzzle this applies at each vertex whose `pi0` is not divisible
by `p`. -/
private lemma validStar_no_two_ones_straight_dec :
    ∀ (idx : Fin 29) (ki ko : ZMod 6),
      LocalIn (validStar idx) (ki + 3) → LocalOut (validStar idx) ko → IsGentleTurn ki ko →
      (∀ k₁ k₂ : ZMod 6, validStar idx k₁ = .one → validStar idx k₂ = .one →
        k₁ = k₂ ∨ k₁ = k₂ + 3) →
      ko = ki ∧ validStar idx ko = .zero := by
  decide

/-- The previous finite check restated for an arbitrary valid star `e`. -/
lemma local_no_two_ones_straight {e : ZMod 6 → PuzzleLabel} (hv : LocalValidEdges e)
    {ki ko : ZMod 6}
    (hi : LocalIn e (ki + 3)) (ho : LocalOut e ko) (hg : IsGentleTurn ki ko)
    (h1 : ∀ k₁ k₂ : ZMod 6, e k₁ = .one → e k₂ = .one → k₁ = k₂ ∨ k₁ = k₂ + 3) :
    ko = ki ∧ e ko = .zero := by
  obtain ⟨idx, rfl⟩ := exists_validStar hv
  exact validStar_no_two_ones_straight_dec idx ki ko hi ho hg h1

/-- If `p ∣ legendrePair r' (u k₁)` and `p ∣ legendrePair r' (u k₂)` for two non-parallel
directions `k₁, k₂ : ZMod 6`, then `p ∣ r'.1 ∧ p ∣ r'.2`. -/
lemma dvd_both_of_legendrePair_nonparallel {p : ℤ} {r' : Vtx} {k₁ k₂ : ZMod 6}
    (hne1 : k₁ ≠ k₂) (hne2 : k₁ ≠ k₂ + 3)
    (h1 : p ∣ legendrePair r' (u k₁)) (h2 : p ∣ legendrePair r' (u k₂)) :
    p ∣ r'.1 ∧ p ∣ r'.2 := by
  rcases direction_cases k₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases direction_cases k₂ with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hne1
    | exact absurd (by decide) hne2
    | (simp only [legendrePair_u_zero, legendrePair_u_one, legendrePair_u_two,
         legendrePair_u_three, legendrePair_u_four, legendrePair_u_five] at h1 h2
       constructor <;>
         first
         | exact h1 | exact h2 | exact dvd_neg.mp h1 | exact dvd_neg.mp h2
         | (have := dvd_add h1 h2; simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this)
         | (have := dvd_sub h1 h2; simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this))

private lemma w1Dir_injective :
    ∀ (dir : ZMod 6) (a b : PuzzleLabel), w1Dir dir a = w1Dir dir b → a = b := by
  decide

/-- At a vertex `v = q + r` of `P = puzzleOfConvexHive g`, the scaled puzzle
`P_p = puzzleOfConvexHive (g.scale p)` has the same 6-edge star at `Φ v = q + p • r`
for every direction `k` staying inside `Tri (k + m)`. -/
theorem edgeDir_scale_eq {k m p : ℕ} (hp : 0 < p)
    {I J K I' J' K' : Finset ℕ}
    (hI : I ⊆ range (k + m)) (hJ : J ⊆ range (k + m)) (hK : K ⊆ range (k + m))
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (hI' : I' ⊆ range (k + p * m)) (hJ' : J' ⊆ range (k + p * m)) (hK' : K' ⊆ range (k + p * m))
    (hcI' : I'.card = k) (hcJ' : J'.card = k) (hcK' : K'.card = k)
    (hα : ∀ i, (hornPart I').rowLen i = p * (hornPart I).rowLen i)
    (hβ : ∀ i, (hornPart J').rowLen i = p * (hornPart J).rowLen i)
    (hγ : ∀ i, (hornPart K').rowLen i = p * (hornPart K).rowLen i)
    (g : ConvexHive k (hornPart I) (hornPart J) (hornPart K))
    {v : Vtx} {dir : ZMod 6} (hv : v ∈ Tri (k + m)) (hvu : v + u dir ∈ Tri (k + m)) :
    let P := puzzleOfConvexHive hI hJ hK hcI hcJ hcK g
    let gp := g.scale p hα hβ hγ
    let Pp := puzzleOfConvexHive hI' hJ' hK' hcI' hcJ' hcK' gp
    let q := pi1 P v
    let r := pi0 P v
    Pp.edgeDir (q + ((p : ℤ) * r.1, (p : ℤ) * r.2)) dir = P.edgeDir v dir := by
  intro P gp Pp q r
  have hin : InRegion k m g.1 q r := by
    have hconv := convexHiveOfPuzzle_puzzleOfConvexHive hI hJ hK hcI hcJ hcK g
    have hpi := convexHiveOfPuzzle_inRegion hI hJ hK hcI hcJ hcK P hv
    rw [hconv] at hpi
    exact hpi
  set l := P.edgeDir v dir
  have hv_sum : q + r = v := by simp [q, r, pi0, hv]
  have hq1 : pi1 P (v + u dir) = q + w1Dir dir l := pi1_step_dir P hv hvu
  have hr1 : pi0 P (v + u dir) = r + w0Dir dir l := pi0_step_dir P hv hvu
  have hin1 : InRegion k m g.1 (q + w1Dir dir l) (r + w0Dir dir l) := by
    have hconv := convexHiveOfPuzzle_puzzleOfConvexHive hI hJ hK hcI hcJ hcK g
    have hpi := convexHiveOfPuzzle_inRegion hI hJ hK hcI hcJ hcK P hvu
    rw [hconv, hq1, hr1] at hpi; exact hpi
  -- Also check `InRegion k m g.1 (q + w1Dir dir l) r`.
  have hin_mid : InRegion k m g.1 (q + w1Dir dir l) r := by
    cases hl : l
    · rw [w1Dir_zero, add_zero]; exact hin
    · rw [hl] at hin1; rw [w0Dir_one, add_zero] at hin1; exact hin1
    · -- `l = .ten`: `v + u (dir + 1)` lies in `Tri (k + m)` and has `pi1 = q + u (dir + 1)`, `pi0 = r`.
      have hrin : RhombIn (k + m) v dir := by
        rcases direction_cases dir with rfl | rfl | rfl | rfl | rfl | rfl
        · exact P.rhombIn_of_ten (d := 0) (by simpa [Puzzle.edgeDir, l] using hl)
        · exact P.rhombIn_of_ten (d := 1) (by simpa [Puzzle.edgeDir, l] using hl)
        · exact P.rhombIn_of_ten (d := 2) (by simpa [Puzzle.edgeDir, l] using hl)
        · have h := P.rhombIn_of_ten (d := 0) (p := v + u 3) (by simpa [Puzzle.edgeDir, l] using hl)
          have h' := h.swap
          have h33 : (0 : ZMod 6) + 3 = 3 := by decide
          have hpp : v + u 3 + u 0 = v := by
            have : (3 : ZMod 6) + 3 = 0 := by decide
            rw [← this]; exact add_u_add_u_three v 3
          simpa [dirZMod, h33, hpp] using h'
        · have h := P.rhombIn_of_ten (d := 1) (p := v + u 4) (by simpa [Puzzle.edgeDir, l] using hl)
          have h' := h.swap
          have h43 : (1 : ZMod 6) + 3 = 4 := by decide
          have hpp : v + u 4 + u 1 = v := by
            have : (4 : ZMod 6) + 3 = 1 := by decide
            rw [← this]; exact add_u_add_u_three v 4
          simpa [dirZMod, h43, hpp] using h'
        · have h := P.rhombIn_of_ten (d := 2) (p := v + u 5) (by simpa [Puzzle.edgeDir, l] using hl)
          have h' := h.swap
          have h53 : (2 : ZMod 6) + 3 = 5 := by decide
          have hpp : v + u 5 + u 2 = v := by
            have : (5 : ZMod 6) + 3 = 2 := by decide
            rw [← this]; exact add_u_add_u_three v 5
          simpa [dirZMod, h53, hpp] using h'
      have hsec := P.validSector hrin.1 hrin.2.1 hrin.2.2.1
      have hnext1 : P.edgeDir v (dir + 1) = .one :=
        validSector_ten_next_one dir _ _ (by rwa [show P.edgeDir v dir = .ten from hl] at hsec)
      have hpi1_n := pi1_step_dir P hrin.1 hrin.2.2.1
      have hpi0_n := pi0_step_dir P hrin.1 hrin.2.2.1
      rw [hnext1, w1Dir_one] at hpi1_n
      rw [hnext1, w0Dir_one, add_zero] at hpi0_n
      have hconv := convexHiveOfPuzzle_puzzleOfConvexHive hI hJ hK hcI hcJ hcK g
      have hpi := convexHiveOfPuzzle_inRegion hI hJ hK hcI hcJ hcK P hrin.2.2.1
      rw [hconv, hpi1_n, hpi0_n] at hpi
      rwa [w1Dir_ten]
  -- Now lift both endpoints to `Pp`.
  set rp : Vtx := ((p : ℤ) * r.1, (p : ℤ) * r.2)
  have hvp_in : q + rp ∈ Tri (k + p * m) := by
    rcases hin.1 with ⟨h1, h2, h3⟩
    rcases smul_mem_tri (p := p) hin.2.1 with ⟨h4, h5, h6⟩
    simp only [Tri, Set.mem_ofPred_eq, rp, Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_mul] at h4 h5 h6 ⊢
    omega
  have hrp_next : rp + w0Dir dir l ∈ Tri (p * m) := by
    rcases hin.2.1 with ⟨h1, h2, h3⟩
    rcases hin1.2.1 with ⟨h4, h5, h6⟩
    simp only [Prod.fst_add, Prod.snd_add] at h4 h5 h6
    have hp1 : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [rp, Prod.fst_add]; nlinarith
    · simp only [rp, Prod.fst_add, Prod.snd_add]; nlinarith
    · simp only [rp, Prod.snd_add]; push_cast; nlinarith
  have hvp_next_in : q + rp + u dir ∈ Tri (k + p * m) := by
    have hsum : q + rp + u dir = (q + w1Dir dir l) + (rp + w0Dir dir l) := by
      simp only [w0Dir]; abel
    rw [hsum]
    rcases hin1.1 with ⟨h1, h2, h3⟩
    rcases hrp_next with ⟨h4, h5, h6⟩
    simp only [Tri, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_mul] at h1 h2 h3 h4 h5 h6 ⊢
    omega
  have hin_p0 : InRegion k (p * m) gp.1 q rp := inRegion_scale_mul hin
  have hin_p1 : InRegion k (p * m) gp.1 (q + w1Dir dir l) (rp + w0Dir dir l) :=
    inRegion_scale_step hp hin_mid hin1 hrp_next
  have hconv_p := convexHiveOfPuzzle_puzzleOfConvexHive hI' hJ' hK' hcI' hcJ' hcK' gp
  have hpi_p0 := convexHiveOfPuzzle_inRegion hI' hJ' hK' hcI' hcJ' hcK' Pp hvp_in
  have hpi_p1 := convexHiveOfPuzzle_inRegion hI' hJ' hK' hcI' hcJ' hcK' Pp hvp_next_in
  rw [hconv_p] at hpi_p0 hpi_p1
  have hq0_eq : pi1 Pp (q + rp) = q :=
    inRegion_unique (by simpa [pi0, hvp_in] using hpi_p0) (by simpa using hin_p0)
  have hq1_eq : pi1 Pp (q + rp + u dir) = q + w1Dir dir l := by
    have hsum : (q + w1Dir dir l) + (rp + w0Dir dir l) = q + rp + u dir := by
      simp only [w0Dir]; abel
    have hpi_p1' : InRegion k (p * m) gp.1 (pi1 Pp (q + rp + u dir))
        ((q + rp + u dir) - pi1 Pp (q + rp + u dir)) := by
      simpa [pi0, hvp_next_in] using hpi_p1
    have hin_p1' : InRegion k (p * m) gp.1 (q + w1Dir dir l)
        ((q + rp + u dir) - (q + w1Dir dir l)) := by
      have : (q + rp + u dir) - (q + w1Dir dir l) = rp + w0Dir dir l := by
        rw [← hsum]; abel
      rw [this]; exact hin_p1
    exact inRegion_unique hpi_p1' hin_p1'
  have hstep_p := pi1_step_dir Pp hvp_in hvp_next_in
  rw [hq0_eq, hq1_eq] at hstep_p
  have hw_eq : w1Dir dir (Pp.edgeDir (q + rp) dir) = w1Dir dir l := by
    have := add_left_cancel hstep_p.symm; exact this
  exact w1Dir_injective dir _ _ hw_eq

/-- **Scaling invariance of absence of gentle loops (KTW §5 Lemma 8 & §6.1):**
If `P = puzzleOfConvexHive g` has no gentle loop, then `Pp = puzzleOfConvexHive (g.scale p)`
also has no gentle loop. -/
theorem no_gentle_loop_scale {k m p : ℕ} (hp : 0 < p)
    {I J K I' J' K' : Finset ℕ}
    (hI : I ⊆ range (k + m)) (hJ : J ⊆ range (k + m)) (hK : K ⊆ range (k + m))
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (hI' : I' ⊆ range (k + p * m)) (hJ' : J' ⊆ range (k + p * m)) (hK' : K' ⊆ range (k + p * m))
    (hcI' : I'.card = k) (hcJ' : J'.card = k) (hcK' : K'.card = k)
    (hα : ∀ i, (hornPart I').rowLen i = p * (hornPart I).rowLen i)
    (hβ : ∀ i, (hornPart J').rowLen i = p * (hornPart J).rowLen i)
    (hγ : ∀ i, (hornPart K').rowLen i = p * (hornPart K).rowLen i)
    (g : ConvexHive k (hornPart I) (hornPart J) (hornPart K))
    (hno : ¬ (puzzleOfConvexHive hI hJ hK hcI hcJ hcK g).HasGentleLoop) :
    ¬ (puzzleOfConvexHive hI' hJ' hK' hcI' hcJ' hcK' (g.scale p hα hβ hγ)).HasGentleLoop := by
  set P := puzzleOfConvexHive hI hJ hK hcI hcJ hcK g
  set gp := g.scale p hα hβ hγ
  set Pp := puzzleOfConvexHive hI' hJ' hK' hcI' hcJ' hcK' gp
  intro hloop
  obtain ⟨L, ⟨γ⟩⟩ := GentleCycle.exists_of_hasGentleLoop hloop
  have hconv := convexHiveOfPuzzle_puzzleOfConvexHive hI hJ hK hcI hcJ hcK g
  have hconv_p := convexHiveOfPuzzle_puzzleOfConvexHive hI' hJ' hK' hcI' hcJ' hcK' gp
  -- Step 1: At any `i : Fin L` where `¬ ((p : ℤ) ∣ (pi0 Pp (γ.v i)).1 ∧ (p : ℤ) ∣ (pi0 Pp (γ.v i)).2)`,
  -- the cycle goes straight along a `.zero` edge.
  have hstraight_nonmul : ∀ i : Fin L,
      ¬ ((p : ℤ) ∣ (pi0 Pp (γ.v i)).1 ∧ (p : ℤ) ∣ (pi0 Pp (γ.v i)).2) →
      γ.d i = γ.d (γ.prev i) ∧ Pp.edgeDir (γ.v i) (γ.d i) = .zero := by
    intro i hndvd
    have hin := γ.mem_inner i
    have hvi : γ.v i ∈ Tri (k + p * m) := inner_subset_tri hin
    have hreg0 := convexHiveOfPuzzle_inRegion hI' hJ' hK' hcI' hcJ' hcK' Pp hvi
    rw [hconv_p] at hreg0
    have h1 : ∀ k₁ k₂ : ZMod 6,
        Pp.edgeDir (γ.v i) k₁ = .one → Pp.edgeDir (γ.v i) k₂ = .one →
        k₁ = k₂ ∨ k₁ = k₂ + 3 := by
      intro k₁ k₂ he1 he2
      by_contra hpar
      push Not at hpar
      have hdvd : ∀ d : ZMod 6, Pp.edgeDir (γ.v i) d = .one →
          (p : ℤ) ∣ legendrePair (pi0 Pp (γ.v i)) (u d) := by
        intro d hd
        have hvu := inner_add_u_mem_tri hin d
        have hreg1 := convexHiveOfPuzzle_inRegion hI' hJ' hK' hcI' hcJ' hcK' Pp hvu
        rw [hconv_p] at hreg1
        have hpi1 := pi1_step_dir Pp hvi hvu
        have hpi0 := pi0_step_dir Pp hvi hvu
        rw [hd, w1Dir_one] at hpi1
        rw [hd, w0Dir_one, add_zero] at hpi0
        rw [hpi1, hpi0] at hreg1
        have hle1 := hreg0.2.2 (pi1 Pp (γ.v i) + u d) hreg1.1
        have hle2 := hreg1.2.2 (pi1 Pp (γ.v i)) hreg0.1
        have heq : gp.1 (pi1 Pp (γ.v i) + u d) - gp.1 (pi1 Pp (γ.v i)) =
            legendrePair (pi0 Pp (γ.v i)) (u d) := by
          have hl := legendrePair_add_right (pi0 Pp (γ.v i)) (pi1 Pp (γ.v i)) (u d)
          linarith
        refine ⟨g.1 (pi1 Pp (γ.v i) + u d) - g.1 (pi1 Pp (γ.v i)), ?_⟩
        rw [← heq]; simp [gp, ConvexHive.scale]; ring
      exact hndvd (dvd_both_of_legendrePair_nonparallel hpar.1 hpar.2 (hdvd k₁ he1) (hdvd k₂ he2))
    exact local_no_two_ones_straight (γ.localValidEdges i) (γ.localIn i) (γ.localOut i)
      (γ.isGentleTurn i) h1
  -- Step 2: There is an index `i₀ : Fin L` where `(p : ℤ)` divides both coordinates of
  -- `pi0 Pp (γ.v i₀)`. Otherwise `γ.d` is constant around the cycle, which contradicts
  -- `L * u d ≠ 0`.
  have hex_mul : ∃ i : Fin L, (p : ℤ) ∣ (pi0 Pp (γ.v i)).1 ∧ (p : ℤ) ∣ (pi0 Pp (γ.v i)).2 := by
    by_contra hall
    push Not at hall
    have hconst : ∀ i : Fin L, γ.d i = γ.d ⟨0, γ.pos⟩ := by
      intro ⟨t, ht⟩
      induction t with
      | zero => rfl
      | succ m ih =>
        have hm : m < L := by omega
        have hst := (hstraight_nonmul ⟨m + 1, ht⟩ (fun ⟨h1, h2⟩ => hall ⟨m + 1, ht⟩ h1 h2)).1
        have hp_eq : γ.prev ⟨m + 1, ht⟩ = ⟨m, hm⟩ := by
          ext; simp only [GentleCycle.prev]
          have : m + 1 + L - 1 = m + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
        rw [hp_eq] at hst
        exact hst.trans (ih hm)
    have hsum : ∀ t : ℕ, t ≤ L →
        γ.v ⟨t % L, Nat.mod_lt _ γ.pos⟩ =
          γ.v ⟨0, γ.pos⟩ + ((t : ℤ) * (u (γ.d ⟨0, γ.pos⟩)).1, (t : ℤ) * (u (γ.d ⟨0, γ.pos⟩)).2) := by
      intro t ht
      induction t with
      | zero => simp
      | succ m ih =>
        have hm : m < L := by omega
        have hih := ih (by omega)
        have hfin : (⟨m % L, Nat.mod_lt _ γ.pos⟩ : Fin L) = ⟨m, hm⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hm)
        rw [hfin] at hih
        have hvn := γ.v_next ⟨m, hm⟩
        rw [hconst ⟨m, hm⟩, hih] at hvn
        change γ.v (γ.next ⟨m, hm⟩) = _
        rw [hvn]; ext <;> (simp; ring)
    have hL0 := hsum L le_rfl
    have hfin0 : (⟨L % L, Nat.mod_lt _ γ.pos⟩ : Fin L) = ⟨0, γ.pos⟩ := Fin.ext (Nat.mod_self L)
    rw [hfin0] at hL0
    have hzero : ((L : ℤ) * (u (γ.d ⟨0, γ.pos⟩)).1, (L : ℤ) * (u (γ.d ⟨0, γ.pos⟩)).2) = 0 := by
      have := congrArg (· - γ.v ⟨0, γ.pos⟩) hL0; simpa using this.symm
    have hLp : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr γ.pos
    have h1 : (L : ℤ) * (u (γ.d ⟨0, γ.pos⟩)).1 = 0 := congrArg Prod.fst hzero
    have h2 : (L : ℤ) * (u (γ.d ⟨0, γ.pos⟩)).2 = 0 := congrArg Prod.snd hzero
    rcases direction_cases (γ.d ⟨0, γ.pos⟩) with hd | hd | hd | hd | hd | hd <;>
      rw [hd] at h1 h2 <;> simp [u_zero, u_one, u_two, u_three, u_four, u_five] at h1 h2 <;> omega
  -- Step 3: For any `i : Fin L` with `p ∣ pi0 Pp (γ.v i)` (say `pi0 Pp (γ.v i) = p • r`),
  -- let `q = pi1 Pp (γ.v i)` and `v_P = q + r ∈ Tri (k + m)`.
  -- Prove `v_P ∈ TriGrid.Inner (k + m)`, `P.IsRegEdge v_P (γ.d i)`, and advance along `γ`
  -- by `1` step (if `.one`) or `p` steps (if `.zero`) to reach another multiple-of-`p` index `j`
  -- with `P.GentleStep (v_P, γ.d i) (v_P', γ.d j)`.
  let isMul : Fin L → Prop := fun i =>
    (p : ℤ) ∣ (pi0 Pp (γ.v i)).1 ∧ (p : ℤ) ∣ (pi0 Pp (γ.v i)).2
  let projV : Fin L → Vtx := fun i =>
    pi1 Pp (γ.v i) + ((pi0 Pp (γ.v i)).1 / (p : ℤ), (pi0 Pp (γ.v i)).2 / (p : ℤ))
  have hproj_in_tri : ∀ i : Fin L, isMul i →
      pi1 Pp (γ.v i) ∈ Tri k ∧
      ((pi0 Pp (γ.v i)).1 / (p : ℤ), (pi0 Pp (γ.v i)).2 / (p : ℤ)) ∈ Tri m ∧
      projV i ∈ Tri (k + m) := by
    intro i ⟨hd1, hd2⟩
    have hvi : γ.v i ∈ Tri (k + p * m) := inner_subset_tri (γ.mem_inner i)
    have hreg := convexHiveOfPuzzle_inRegion hI' hJ' hK' hcI' hcJ' hcK' Pp hvi
    rw [hconv_p] at hreg
    have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
    rcases hd1 with ⟨a, ha⟩; rcases hd2 with ⟨b, hb⟩
    have ha_eq : (pi0 Pp (γ.v i)).1 / (p : ℤ) = a := by
      rw [ha, Int.mul_ediv_cancel_left _ (ne_of_gt hp_pos)]
    have hb_eq : (pi0 Pp (γ.v i)).2 / (p : ℤ) = b := by
      rw [hb, Int.mul_ediv_cancel_left _ (ne_of_gt hp_pos)]
    have hr_in : (a, b) ∈ Tri m := by
      rcases hreg.2.1 with ⟨h1, h2, h3⟩
      rw [ha] at h1 h2; rw [hb] at h2 h3; push_cast at h3
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    refine ⟨hreg.1, by rwa [ha_eq, hb_eq], ?_⟩
    rcases hreg.1 with ⟨h1, h2, h3⟩
    rcases hr_in with ⟨h4, h5, h6⟩
    simp only [projV, ha_eq, hb_eq, Tri, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
    exact ⟨by omega, by omega, by omega⟩
  have hproj_inRegion : ∀ i : Fin L, isMul i →
      InRegion k m g.1 (pi1 Pp (γ.v i))
        ((pi0 Pp (γ.v i)).1 / (p : ℤ), (pi0 Pp (γ.v i)).2 / (p : ℤ)) := by
    intro i hi
    have htri := hproj_in_tri i hi
    have hvi : γ.v i ∈ Tri (k + p * m) := inner_subset_tri (γ.mem_inner i)
    have hreg := convexHiveOfPuzzle_inRegion hI' hJ' hK' hcI' hcJ' hcK' Pp hvi
    rw [hconv_p] at hreg
    have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
    rcases hi with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have ha_eq : (pi0 Pp (γ.v i)).1 / (p : ℤ) = a := by
      rw [ha, Int.mul_ediv_cancel_left _ (ne_of_gt hp_pos)]
    have hb_eq : (pi0 Pp (γ.v i)).2 / (p : ℤ) = b := by
      rw [hb, Int.mul_ediv_cancel_left _ (ne_of_gt hp_pos)]
    refine ⟨htri.1, htri.2.1, fun q' hq' => ?_⟩
    have hle := hreg.2.2 q' hq'
    simp only [gp, ConvexHive.scale] at hle
    have hl : ∀ w : Vtx, legendrePair (pi0 Pp (γ.v i)) w = (p : ℤ) * legendrePair (a, b) w := by
      intro w; simp [legendrePair, ha, hb]; ring
    rw [hl, hl] at hle
    rw [ha_eq, hb_eq]
    nlinarith
  have hproj_pi : ∀ i : Fin L, isMul i →
      pi1 P (projV i) = pi1 Pp (γ.v i) ∧
      pi0 P (projV i) = ((pi0 Pp (γ.v i)).1 / (p : ℤ), (pi0 Pp (γ.v i)).2 / (p : ℤ)) := by
    intro i hi
    have htri := hproj_in_tri i hi
    have hin := hproj_inRegion i hi
    have hpi := convexHiveOfPuzzle_inRegion hI hJ hK hcI hcJ hcK P htri.2.2
    rw [hconv] at hpi
    have hq_eq : pi1 P (projV i) = pi1 Pp (γ.v i) := by
      have hpi' : InRegion k m g.1 (pi1 P (projV i)) (projV i - pi1 P (projV i)) := by
        simpa [pi0, htri.2.2] using hpi
      have hin' : InRegion k m g.1 (pi1 Pp (γ.v i)) (projV i - pi1 Pp (γ.v i)) := by
        have : projV i - pi1 Pp (γ.v i) =
            ((pi0 Pp (γ.v i)).1 / (p : ℤ), (pi0 Pp (γ.v i)).2 / (p : ℤ)) := by
          simp [projV]
        rw [this]; exact hin
      exact inRegion_unique hpi' hin'
    refine ⟨hq_eq, ?_⟩
    rw [pi0, ite_eq_left_iff.mpr (fun h => absurd htri.2.2 h), hq_eq]
    simp [projV]
  have hproj_inner : ∀ i : Fin L, isMul i → projV i ∈ TriGrid.Inner (k + m) := by
    intro i hi
    have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
    rcases hi with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have ha_eq : (pi0 Pp (γ.v i)).1 / (p : ℤ) = a := by
      rw [ha, Int.mul_ediv_cancel_left _ (ne_of_gt hp_pos)]
    have hb_eq : (pi0 Pp (γ.v i)).2 / (p : ℤ) = b := by
      rw [hb, Int.mul_ediv_cancel_left _ (ne_of_gt hp_pos)]
    have htri := hproj_in_tri i ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hvi_in := γ.mem_inner i
    have hv_sum : γ.v i = pi1 Pp (γ.v i) + pi0 Pp (γ.v i) := by
      simp [pi0, inner_subset_tri hvi_in]
    rcases htri.1 with ⟨h1, h2, h3⟩
    rcases htri.2.1 with ⟨h4, h5, h6⟩
    rw [ha_eq, hb_eq] at h4 h5 h6
    rcases hvi_in with ⟨hi1, hi2, hi3⟩
    rw [hv_sum] at hi1 hi2 hi3
    simp only [Prod.fst_add, Prod.snd_add, ha, hb] at hi1 hi2 hi3
    simp only [TriGrid.Inner, Set.mem_ofPred_eq, projV, ha_eq, hb_eq, Prod.fst_add, Prod.snd_add]
    refine ⟨?_, ?_, ?_⟩
    · by_contra hle; have h0 : (pi1 Pp (γ.v i)).1 = 0 ∧ a = 0 := by omega
      nlinarith
    · by_contra hle; have h0 : (pi1 Pp (γ.v i)).1 = (pi1 Pp (γ.v i)).2 ∧ a = b := by omega
      nlinarith
    · by_contra hle
      have h0 : (pi1 Pp (γ.v i)).2 = k ∧ b = m := by omega
      push_cast at hi3; nlinarith
  -- Star equality at every `isMul` vertex.
  have hproj_star : ∀ (i : Fin L), isMul i → ∀ dir : ZMod 6,
      P.edgeDir (projV i) dir = Pp.edgeDir (γ.v i) dir := by
    intro i hi dir
    have hinner := hproj_inner i hi
    have hpi := hproj_pi i hi
    have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
    rcases hi with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have ha_eq : (pi0 Pp (γ.v i)).1 / (p : ℤ) = a := by
      rw [ha, Int.mul_ediv_cancel_left _ (ne_of_gt hp_pos)]
    have hb_eq : (pi0 Pp (γ.v i)).2 / (p : ℤ) = b := by
      rw [hb, Int.mul_ediv_cancel_left _ (ne_of_gt hp_pos)]
    have heq := edgeDir_scale_eq hp hI hJ hK hcI hcJ hcK hI' hJ' hK' hcI' hcJ' hcK'
      hα hβ hγ g (inner_subset_tri hinner) (inner_add_u_mem_tri hinner dir)
    dsimp only at heq
    rw [hpi.1, hpi.2, ha_eq, hb_eq] at heq
    have hv_eq : pi1 Pp (γ.v i) + ((p : ℤ) * a, (p : ℤ) * b) = γ.v i := by
      have hsum : pi1 Pp (γ.v i) + pi0 Pp (γ.v i) = γ.v i := by
        simp [pi0, inner_subset_tri (γ.mem_inner i)]
      calc pi1 Pp (γ.v i) + ((p : ℤ) * a, (p : ℤ) * b)
          = pi1 Pp (γ.v i) + pi0 Pp (γ.v i) := by congr 1; exact Prod.ext ha.symm hb.symm
        _ = γ.v i := hsum
    rw [hv_eq] at heq
    exact heq.symm
  -- Step 4: Every `isMul` vertex `i` advances (in 1 step if `.one`, or `p` steps if `.zero`)
  -- to another `isMul` vertex `j` with `P.GentleStep (projV i, γ.d i) (projV j, γ.d j)`.
  have hadvance : ∀ i : Fin L, isMul i →
      ∃ j : Fin L, isMul j ∧ P.GentleStep (projV i, γ.d i) (projV j, γ.d j) := by
    intro i hi
    have hreg_p : P.IsRegEdge (projV i) (γ.d i) := by
      rw [← P.localOut_iff_isRegEdge (hproj_inner i hi)]
      have hlo := γ.localOut i
      have hfun : P.edgeDir (projV i) = Pp.edgeDir (γ.v i) := funext (hproj_star i hi)
      rw [hfun]; exact hlo
    have hne_ten : Pp.edgeDir (γ.v i) (γ.d i) ≠ .ten :=
      Pp.edgeDir_ne_ten_of_isRegEdge (γ.isRegEdge i)
    cases hlab : Pp.edgeDir (γ.v i) (γ.d i)
    · -- `.zero` edge: advance `p` steps along `γ`.
      have hwalk : ∀ t : ℕ, 1 ≤ t → t ≤ p →
          let idx : Fin L := ⟨(i.val + t) % L, Nat.mod_lt _ γ.pos⟩
          γ.v idx = γ.v i + ((t : ℤ) * (u (γ.d i)).1, (t : ℤ) * (u (γ.d i)).2) ∧
          pi1 Pp (γ.v idx) = pi1 Pp (γ.v i) ∧
          pi0 Pp (γ.v idx) = pi0 Pp (γ.v i) + ((t : ℤ) * (u (γ.d i)).1, (t : ℤ) * (u (γ.d i)).2) ∧
          γ.d (γ.prev idx) = γ.d i ∧
          (t < p → γ.d idx = γ.d i ∧ Pp.edgeDir (γ.v idx) (γ.d idx) = .zero) := by
        intro t ht1 htp
        induction t with
        | zero => omega
        | succ s ih =>
          by_cases hs0 : s = 0
          · subst hs0
            set idx : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ γ.pos⟩
            have hidx_n : idx = γ.next i := rfl
            have hvn : γ.v idx = γ.v i + u (γ.d i) := γ.v_next i
            have hvi := inner_subset_tri (γ.mem_inner i)
            have hvidx := inner_subset_tri (γ.mem_inner idx)
            have hpi1 := pi1_step_dir Pp hvi (by rwa [← hvn])
            have hpi0 := pi0_step_dir Pp hvi (by rwa [← hvn])
            rw [hlab, w1Dir_zero, add_zero] at hpi1
            rw [hlab, w0Dir_zero] at hpi0
            rw [← hvn] at hpi1 hpi0
            have hpr : γ.prev idx = i := γ.prev_next i
            refine ⟨by simp [hvn], hpi1, by simp [hpi0], by rw [hpr], fun hlt => ?_⟩
            have hnm : ¬ isMul idx := by
              intro ⟨h1, h2⟩
              rw [hpi0] at h1 h2
              have hd1 : (p : ℤ) ∣ (u (γ.d i)).1 := (Int.dvd_add_right hi.1).mp h1
              have hd2 : (p : ℤ) ∣ (u (γ.d i)).2 := (Int.dvd_add_right hi.2).mp h2
              have hp2 : (2 : ℤ) ≤ (p : ℤ) := by omega
              rcases direction_cases (γ.d i) with h | h | h | h | h | h <;>
                rw [h] at hd1 hd2 <;>
                simp [u_zero, u_one, u_two, u_three, u_four, u_five] at hd1 hd2
              all_goals
                first
                | (have := Int.le_of_dvd (by norm_num) hd1; omega)
                | (have := Int.le_of_dvd (by norm_num) hd2; omega)
            have hst := hstraight_nonmul idx hnm
            rw [hpr] at hst
            exact hst
          · have hih := ih (by omega) (by omega)
            set prev_idx : Fin L := ⟨(i.val + s) % L, Nat.mod_lt _ γ.pos⟩
            set idx : Fin L := ⟨(i.val + (s + 1)) % L, Nat.mod_lt _ γ.pos⟩
            have hidx_n : idx = γ.next prev_idx := by
              ext; simp only [idx, prev_idx, GentleCycle.next, Nat.mod_add_mod]
              have : i.val + (s + 1) = i.val + s + 1 := by omega
              rw [this]
            have hpr : γ.prev idx = prev_idx := by rw [hidx_n, γ.prev_next]
            have ⟨hd_prev, hlab_prev⟩ := hih.2.2.2.2 (by omega)
            have hvn : γ.v idx = γ.v prev_idx + u (γ.d i) := by
              rw [hidx_n, γ.v_next prev_idx, hd_prev]
            have hv_eq : γ.v idx = γ.v i + (((s + 1 : ℕ) : ℤ) * (u (γ.d i)).1,
                ((s + 1 : ℕ) : ℤ) * (u (γ.d i)).2) := by
              rw [hvn, hih.1]; ext <;> (simp; ring)
            have hvp := inner_subset_tri (γ.mem_inner prev_idx)
            have hvidx := inner_subset_tri (γ.mem_inner idx)
            have hpi1 := pi1_step_dir Pp hvp (by rwa [← hvn])
            have hpi0 := pi0_step_dir Pp hvp (by rwa [← hvn])
            rw [← hd_prev, hlab_prev, w1Dir_zero, add_zero, hd_prev] at hpi1
            rw [← hd_prev, hlab_prev, w0Dir_zero, hd_prev] at hpi0
            rw [← hvn] at hpi1 hpi0
            have hpi1' : pi1 Pp (γ.v idx) = pi1 Pp (γ.v i) := hpi1.trans hih.2.1
            have hpi0' : pi0 Pp (γ.v idx) = pi0 Pp (γ.v i) +
                (((s + 1 : ℕ) : ℤ) * (u (γ.d i)).1, ((s + 1 : ℕ) : ℤ) * (u (γ.d i)).2) := by
              rw [hpi0, hih.2.2.1]; ext <;> (simp; ring)
            refine ⟨hv_eq, hpi1', hpi0', by rw [hpr, hd_prev], fun hlt => ?_⟩
            have hnm : ¬ isMul idx := by
              intro ⟨h1, h2⟩
              rw [hpi0'] at h1 h2
              set c : ℤ := ((s + 1 : ℕ) : ℤ)
              have hd1 : (p : ℤ) ∣ c * (u (γ.d i)).1 := (Int.dvd_add_right hi.1).mp h1
              have hd2 : (p : ℤ) ∣ c * (u (γ.d i)).2 := (Int.dvd_add_right hi.2).mp h2
              have hltz : (0 : ℤ) < c ∧ c < (p : ℤ) := by omega
              rcases direction_cases (γ.d i) with h | h | h | h | h | h <;>
                rw [h] at hd1 hd2 <;>
                simp [u_zero, u_one, u_two, u_three, u_four, u_five] at hd1 hd2
              all_goals
                first
                | (have := Int.le_of_dvd hltz.1 hd1; omega)
                | (have := Int.le_of_dvd hltz.1 hd2; omega)
            have hst := hstraight_nonmul idx hnm
            rw [hpr, hd_prev] at hst
            exact hst
      have hw := hwalk p hp le_rfl
      set j : Fin L := ⟨(i.val + p) % L, Nat.mod_lt _ γ.pos⟩
      have hj_mul : isMul j := by
        simp only [isMul, hw.2.2.1, Prod.fst_add, Prod.snd_add]
        exact ⟨dvd_add hi.1 ⟨(u (γ.d i)).1, rfl⟩, dvd_add hi.2 ⟨(u (γ.d i)).2, rfl⟩⟩
      have hreg_j : P.IsRegEdge (projV j) (γ.d j) := by
        rw [← P.localOut_iff_isRegEdge (hproj_inner j hj_mul)]
        have hlo := γ.localOut j
        have hfun : P.edgeDir (projV j) = Pp.edgeDir (γ.v j) := funext (hproj_star j hj_mul)
        rw [hfun]; exact hlo
      have hproj_step : projV j = projV i + u (γ.d i) := by
        have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
        simp only [projV, hw.2.1, hw.2.2.1, Prod.fst_add, Prod.snd_add]
        have hd1 : ((pi0 Pp (γ.v i)).1 + (p : ℤ) * (u (γ.d i)).1) / (p : ℤ) =
            (pi0 Pp (γ.v i)).1 / (p : ℤ) + (u (γ.d i)).1 := by
          rw [Int.add_mul_ediv_left _ _ (ne_of_gt hp_pos)]
        have hd2 : ((pi0 Pp (γ.v i)).2 + (p : ℤ) * (u (γ.d i)).2) / (p : ℤ) =
            (pi0 Pp (γ.v i)).2 / (p : ℤ) + (u (γ.d i)).2 := by
          rw [Int.add_mul_ediv_left _ _ (ne_of_gt hp_pos)]
        rw [hd1, hd2]; ext <;> simp <;> ring
      have hturn : IsGentleTurn (γ.d i) (γ.d j) := by
        have := γ.isGentleTurn j; rwa [hw.2.2.2.1] at this
      exact ⟨j, hj_mul, hreg_p, hreg_j, hproj_step, hturn⟩
    · -- `.one` edge: advance `1` step along `γ`.
      set j := γ.next i
      have hvn := γ.v_next i
      have hvi := inner_subset_tri (γ.mem_inner i)
      have hvj := inner_subset_tri (γ.mem_inner j)
      have hpi1 := pi1_step_dir Pp hvi (by rwa [← hvn])
      have hpi0 := pi0_step_dir Pp hvi (by rwa [← hvn])
      rw [hlab, w1Dir_one] at hpi1
      rw [hlab, w0Dir_one, add_zero] at hpi0
      rw [← hvn] at hpi1 hpi0
      have hj_mul : isMul j := by simp only [isMul, j, hpi0]; exact hi
      have hreg_j : P.IsRegEdge (projV j) (γ.d j) := by
        rw [← P.localOut_iff_isRegEdge (hproj_inner j hj_mul)]
        have hlo := γ.localOut j
        have hfun : P.edgeDir (projV j) = Pp.edgeDir (γ.v j) := funext (hproj_star j hj_mul)
        rw [hfun]; exact hlo
      have hproj_step : projV j = projV i + u (γ.d i) := by
        simp only [projV, j, hpi1, hpi0]; abel
      have hturn : IsGentleTurn (γ.d i) (γ.d j) := by
        have := γ.isGentleTurn j; rwa [γ.prev_next] at this
      exact ⟨j, hj_mul, hreg_p, hreg_j, hproj_step, hturn⟩
    · exact absurd hlab hne_ten
  -- Step 5: Starting from `i₀`, iterate `hadvance` in the finite type `Fin L` → pigeonhole gives
  -- a gentle loop in `P`, contradicting `hno`.
  classical
  obtain ⟨i₀, hi₀⟩ := hex_mul
  let stepFn : {i : Fin L // isMul i} → {i : Fin L // isMul i} :=
    fun ⟨i, hi⟩ => ⟨(hadvance i hi).choose, (hadvance i hi).choose_spec.1⟩
  have hstepFn : ∀ x : {i : Fin L // isMul i},
      P.GentleStep (projV x.1, γ.d x.1) (projV (stepFn x).1, γ.d (stepFn x).1) :=
    fun ⟨i, hi⟩ => (hadvance i hi).choose_spec.2
  let seq : ℕ → {i : Fin L // isMul i} := fun t => stepFn^[t] ⟨i₀, hi₀⟩
  have hnot_inj : ¬ Function.Injective seq := by
    intro hinj
    have := Finite.of_injective seq hinj
    exact not_finite ℕ
  simp only [Function.Injective, not_forall] at hnot_inj
  obtain ⟨a, b, hab, hne⟩ := hnot_inj
  -- Without loss of generality `a < b`:
  have hlt : ∃ a b : ℕ, a < b ∧ seq a = seq b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, hab⟩
    · exact ⟨b, a, h, hab.symm⟩
  obtain ⟨a, b, hab_lt, hab_eq⟩ := hlt
  have htr : ∀ d : ℕ, 1 ≤ d →
      Relation.TransGen P.GentleStep
        (projV (seq a).1, γ.d (seq a).1) (projV (seq (a + d)).1, γ.d (seq (a + d)).1) := by
    intro d hd
    induction d with
    | zero => omega
    | succ s ih =>
      by_cases hs : s = 0
      · subst hs
        have hstep : seq (a + 1) = stepFn (seq a) := by
          simp [seq, Function.iterate_succ_apply']
        rw [hstep]
        exact Relation.TransGen.single (hstepFn (seq a))
      · have hprev := ih (by omega)
        have hstep : seq (a + (s + 1)) = stepFn (seq (a + s)) := by
          simp [seq, ← add_assoc, Function.iterate_succ_apply']
        rw [hstep]
        exact Relation.TransGen.tail hprev (hstepFn (seq (a + s)))
  have hloopP : P.HasGentleLoop := by
    refine ⟨(projV (seq a).1, γ.d (seq a).1), ?_⟩
    have h := htr (b - a) (by omega)
    have hba : a + (b - a) = b := by omega
    rw [hba, ← hab_eq] at h
    exact h
  exact hno hloopP

/-! ### 4. Encoding partitions as Horn subsets and Fulton's conjecture (KTW §6.1) -/

/-- The `k`-element subset of `range (k + m)` whose `hornPart` is `ρ`, for any Young diagram `ρ`
fitting inside a `k × m` rectangle (`ρ.length ≤ k` and `∀ i, ρ.rowLen i ≤ m`). -/
def hornSet (k : ℕ) (ρ : YoungDiagram) : Finset ℕ :=
  (Finset.range k).image (fun t => t + ρ.rowLen (k - 1 - t))

/-- The enumeration `t ↦ t + ρ_{k-1-t}` of `hornSet k ρ` is strictly increasing. -/
lemma hornSet_strictMono (k : ℕ) (ρ : YoungDiagram) :
    StrictMonoOn (fun t => t + ρ.rowLen (k - 1 - t)) (Finset.range k : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have hanti : ρ.rowLen (k - 1 - a) ≤ ρ.rowLen (k - 1 - b) :=
    ρ.rowLen_anti (k - 1 - b) (k - 1 - a) (by omega)
  dsimp only; omega

/-- If every part of `ρ` is at most `m`, then `hornSet k ρ` is a subset of `range (k + m)`. -/
lemma hornSet_subset_range {k m : ℕ} {ρ : YoungDiagram} (hm : ∀ i, ρ.rowLen i ≤ m) :
    hornSet k ρ ⊆ range (k + m) := by
  intro x hx
  simp only [hornSet, Finset.mem_image, Finset.mem_range] at hx ⊢
  obtain ⟨t, ht, rfl⟩ := hx
  have := hm (k - 1 - t)
  omega

/-- The set `hornSet k ρ` has `k` elements. -/
lemma hornSet_card (k : ℕ) (ρ : YoungDiagram) : (hornSet k ρ).card = k := by
  rw [hornSet, Finset.card_image_of_injOn (hornSet_strictMono k ρ).injOn, Finset.card_range]

/-- `hornPart (hornSet k ρ) = ρ` whenever `ρ.length ≤ k`. -/
theorem hornPart_hornSet {k : ℕ} {ρ : YoungDiagram} (hlen : ρ.length ≤ k) :
    hornPart (hornSet k ρ) = ρ := by
  have hc := hornSet_card k ρ
  -- The increasing enumeration of `hornSet k ρ` is `t ↦ t + ρ_{k-1-t}`.
  let f : Fin k ↪o ℕ :=
    OrderEmbedding.ofStrictMono (fun t : Fin k => t.val + ρ.rowLen (k - 1 - t.val)) (by
      intro a b hab
      have hanti : ρ.rowLen (k - 1 - a.val) ≤ ρ.rowLen (k - 1 - b.val) :=
        ρ.rowLen_anti (k - 1 - b.val) (k - 1 - a.val) (by omega)
      have : a.val < b.val := hab
      dsimp only; omega)
  have hrange : Set.range f = (hornSet k ρ : Set ℕ) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, hornSet, Finset.mem_image, Finset.mem_range, f]
    constructor
    · rintro ⟨⟨t, ht⟩, rfl⟩; exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
  have hemb : (hornSet k ρ).orderEmbOfFin hc = f := by
    have h1 := (hornSet k ρ).range_orderEmbOfFin hc
    exact OrderEmbedding.eq_of_range_eq (h1.trans hrange.symm)
  have hf : ∀ t : Fin k, f t = t.val + ρ.rowLen (k - 1 - t.val) := fun _ => rfl
  have hrow_eq : ∀ r : ℕ, (hornPart (hornSet k ρ)).rowLen r = ρ.rowLen r := by
    intro r
    by_cases hr : r < k
    · have hrow := hornPart_rowLen hc ⟨r, hr⟩
      rw [hemb, hf] at hrow
      dsimp only at hrow
      have hsub : k - 1 - (k - 1 - r) = r := by omega
      rw [hsub] at hrow
      omega
    · have h1 : (hornPart (hornSet k ρ)).rowLen r = 0 := by
        by_contra hne
        have hmem : (r, 0) ∈ hornPart (hornSet k ρ) :=
          YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
        have hrlt : r < (hornPart (hornSet k ρ)).length := YoungDiagram.mem_iff_lt_colLen.mp hmem
        have hle : (hornPart (hornSet k ρ)).length ≤ k := (hornPart_length_le _).trans hc.le
        omega
      have h2 : ρ.rowLen r = 0 := by
        by_contra hne
        have hmem : (r, 0) ∈ ρ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
        have hrlt : r < ρ.length := YoungDiagram.mem_iff_lt_colLen.mp hmem
        omega
      rw [h1, h2]
  ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow_eq]

/-- **Fulton's conjecture (KTW `arXiv:math/0107011v2`, §6.1, p. 26):**
If `lrCoeff μ ν lam = 1` and `0 < p`, then scaling all three diagrams horizontally by `p`
(`rowLen i ↦ p * rowLen i`) preserves Littlewood–Richardson multiplicity one. -/
theorem lrCoeff_stretch_eq_one {p : ℕ} (hp : 0 < p) {μ ν lam μ' ν' lam' : YoungDiagram}
    (hμ : ∀ i, μ'.rowLen i = p * μ.rowLen i)
    (hν : ∀ i, ν'.rowLen i = p * ν.rowLen i)
    (hlam : ∀ i, lam'.rowLen i = p * lam.rowLen i)
    (hc : lrCoeff μ ν lam = 1) :
    lrCoeff μ' ν' lam' = 1 := by
  let k := max (max μ.length ν.length) lam.length
  let m := max (max (μ.rowLen 0) (ν.rowLen 0)) (lam.rowLen 0)
  have hlen_μ : μ.length ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hlen_ν : ν.length ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hlen_lam : lam.length ≤ k := le_max_right _ _
  have hm_μ : ∀ i, μ.rowLen i ≤ m := fun i =>
    (μ.rowLen_anti 0 i (Nat.zero_le i)).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm_ν : ∀ i, ν.rowLen i ≤ m := fun i =>
    (ν.rowLen_anti 0 i (Nat.zero_le i)).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  have hm_lam : ∀ i, lam.rowLen i ≤ m := fun i =>
    (lam.rowLen_anti 0 i (Nat.zero_le i)).trans (le_max_right _ _)
  have hlen_μ' : μ'.length ≤ k := by
    by_contra hlt; push Not at hlt
    have hmem : (k, 0) ∈ μ' := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    have hpos : 0 < μ'.rowLen k := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    rw [hμ] at hpos
    have hpos0 : 0 < μ.rowLen k := Nat.pos_of_mul_pos_left hpos
    have : k < μ.length := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos0)
    omega
  have hlen_ν' : ν'.length ≤ k := by
    by_contra hlt; push Not at hlt
    have hmem : (k, 0) ∈ ν' := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    have hpos : 0 < ν'.rowLen k := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    rw [hν] at hpos
    have hpos0 : 0 < ν.rowLen k := Nat.pos_of_mul_pos_left hpos
    have : k < ν.length := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos0)
    omega
  have hlen_lam' : lam'.length ≤ k := by
    by_contra hlt; push Not at hlt
    have hmem : (k, 0) ∈ lam' := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    have hpos : 0 < lam'.rowLen k := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    rw [hlam] at hpos
    have hpos0 : 0 < lam.rowLen k := Nat.pos_of_mul_pos_left hpos
    have : k < lam.length := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos0)
    omega
  let I := hornSet k μ; let J := hornSet k ν; let K := hornSet k lam
  let I' := hornSet k μ'; let J' := hornSet k ν'; let K' := hornSet k lam'
  have hI : I ⊆ range (k + m) := hornSet_subset_range hm_μ
  have hJ : J ⊆ range (k + m) := hornSet_subset_range hm_ν
  have hK : K ⊆ range (k + m) := hornSet_subset_range hm_lam
  have hcI : I.card = k := hornSet_card k μ
  have hcJ : J.card = k := hornSet_card k ν
  have hcK : K.card = k := hornSet_card k lam
  have hI' : I' ⊆ range (k + p * m) :=
    hornSet_subset_range (fun i => by rw [hμ]; exact Nat.mul_le_mul_left p (hm_μ i))
  have hJ' : J' ⊆ range (k + p * m) :=
    hornSet_subset_range (fun i => by rw [hν]; exact Nat.mul_le_mul_left p (hm_ν i))
  have hK' : K' ⊆ range (k + p * m) :=
    hornSet_subset_range (fun i => by rw [hlam]; exact Nat.mul_le_mul_left p (hm_lam i))
  have hcI' : I'.card = k := hornSet_card k μ'
  have hcJ' : J'.card = k := hornSet_card k ν'
  have hcK' : K'.card = k := hornSet_card k lam'
  have hpI : hornPart I = μ := hornPart_hornSet hlen_μ
  have hpJ : hornPart J = ν := hornPart_hornSet hlen_ν
  have hpK : hornPart K = lam := hornPart_hornSet hlen_lam
  have hpI' : hornPart I' = μ' := hornPart_hornSet hlen_μ'
  have hpJ' : hornPart J' = ν' := hornPart_hornSet hlen_ν'
  have hpK' : hornPart K' = lam' := hornPart_hornSet hlen_lam'
  have hα : ∀ i, (hornPart I').rowLen i = p * (hornPart I).rowLen i := by rw [hpI', hpI]; exact hμ
  have hβ : ∀ i, (hornPart J').rowLen i = p * (hornPart J).rowLen i := by rw [hpJ', hpJ]; exact hν
  have hγ : ∀ i, (hornPart K').rowLen i = p * (hornPart K).rowLen i := by rw [hpK', hpK]; exact hlam
  -- 1. Unique puzzle `P` for `(I, J, K)`:
  have hc' : lrCoeff (hornPart I) (hornPart J) (hornPart K) = 1 := by
    rw [hpI, hpJ, hpK]; exact hc
  obtain ⟨⟨⟨P⟩, hP_uniq⟩⟩ :=
    (lrCoeff_hornPart_eq_one_iff_unique_puzzle hI hJ hK hcI hcJ hcK).mp hc'
  -- 2. By KTW Theorem 7, `P` has no gentle loops:
  have hno_P : ¬ P.HasGentleLoop := P.no_gentle_loop_of_rigid hP_uniq
  -- 3. Convert `P` to its `ConvexHive` `g` and scale by `p` to obtain `Pp`:
  let g := convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P
  have hP_eq : puzzleOfConvexHive hI hJ hK hcI hcJ hcK g = P :=
    puzzleOfConvexHive_convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P
  have hno_g : ¬ (puzzleOfConvexHive hI hJ hK hcI hcJ hcK g).HasGentleLoop := by
    rwa [hP_eq]
  have hno_Pp := no_gentle_loop_scale hp hI hJ hK hcI hcJ hcK hI' hJ' hK' hcI' hcJ' hcK'
    hα hβ hγ g hno_g
  -- 4. By KTW Theorem 6, `Pp` is rigid.
  let Pp := puzzleOfConvexHive hI' hJ' hK' hcI' hcJ' hcK' (g.scale p hα hβ hγ)
  have hPp_rig : Pp.IsRigid :=
    Pp.rigid_of_no_gentle_loop hI' hJ' hK' hcI' hcJ' hcK' hno_Pp
  -- 5. By the puzzle–hive bijection, `lrCoeff μ' ν' lam' = 1`.
  rw [← hpI', ← hpJ', ← hpK']
  exact (lrCoeff_hornPart_eq_one_iff_unique_puzzle hI' hJ' hK' hcI' hcJ' hcK').mpr ⟨⟨⟨Pp⟩, hPp_rig⟩⟩

end Hive
