import StanleyConj.MacdonaldStarProjection
import Mathlib.Tactic.LinearCombination

/-!
# The restriction to a diagonal wall with a residual cone

This module extracts the window factors at a diagonal pivot of the three-block board, where
the projected cone is not an orthant, `MacdonaldFlow.Wall.Diagonal.diagonal_wall`. The free
window coordinates give the usual factors, and the remaining sum is left as a sum over the
faces of a coordinate section.

**The diagonal pivot.** On the three-block board of `MacdonaldJointWall` (rows A, B, columns
C, D, blocks AC, BC and BD), take the pivot A_i C_j in the block AC. In projected coordinates
the window coordinates of AC are free. The margins r_B on B and c_D on D are subject to one
inequality, ‖c_D‖₁ ≤ ‖r_B‖₁. Equation (2) of the source evaluates the restriction as
η W^{AC} Γ(C_j B, D/C_j). Here W^{AC} is the product of Ω(v) := (1 − z v)/(1 − v), with
z := 1 − η, over the values v of the window boxes of the pivot in AC; C_j B and D/C_j are the
lists (C_j B_k)_k and (D_h/C_j)_h; and Γ(x, y) is the sum of η^{#supp r + #supp c} x^r y^c over
the nonnegative integral vectors r, c with ‖r‖₁ ≥ ‖c‖₁.

**Lean form.** The notation of `MacdonaldOpenCones` is used for rays ρ_e, supports supp a,
indicators 𝟙_S and translations τ_m. Let I be a finite set of coordinates, D : (E → ℕ) → ℤ^I an
additive map and δ_i the unit vector of ℤ^I at i. The support supp m of a margin m ∈ ℤ^I is
the set of coordinates where m is positive (`MacdonaldFlow.Wall.Diagonal.support`). A map ∂
from E to sets of coordinates is an incidence map for D (`MacdonaldFlow.Wall.Diagonal.Incidence`)
if supp(D a) = ⋃_{e ∈ supp a} ∂e for every a. Write ∂S := ⋃_{e ∈ S} ∂e. If every ray is
nonnegative, ∂e := supp ρ_e is an incidence map. For a set J of coordinates, the support
weight w_J(T) of a set T of coordinates (`MacdonaldFlow.Wall.Diagonal.weight η J T`) is η^{|T|}
if T is disjoint from J and 0 otherwise. For a family A of faces and a character χ, the
restricted sum (`MacdonaldFlow.Wall.Diagonal.restricted`) is

  Σ_J := ∑_{S ∈ A} w_J(∂S) ∏_{e ∈ S} χ(ρ_e)/(1 − χ(ρ_e)).

For A the star of a tiling of the lifted map, η Σ_∅ is the star sum with one factor η for each
positive coordinate. For a larger J only the faces with ∂S disjoint from J contribute, which
are the faces whose projected points vanish on J. A coordinate i is free
(`MacdonaldFlow.Wall.Diagonal.Free`) if m_i ≥ 0 on the range of D and m − δ_i lies in the range
exactly when m does and m_i > 0.

**Main results.**

* `MacdonaldFlow.Wall.Diagonal.split_free`: for a tiling A of D with incidence map ∂, a
  character χ with χ(0) = 1 and χ(ρ_e) ≠ 1, and a set J of free coordinates with χ(δ_i) ≠ 1,
  Σ_∅ = ∏_{i ∈ J} (1 + η χ(δ_i)/(1 − χ(δ_i))) · Σ_J.
* `MacdonaldFlow.Wall.Diagonal.range_of_pairs`: if the unit vectors δ_i with i ∉ L and the sums
  δ_i + δ_j with i ∈ L and j ∈ R lie in the range of D, with L and R disjoint, then every
  nonnegative m with ∑_{i ∈ L} m_i ≤ ∑_{j ∈ R} m_j lies in the range.
* `MacdonaldFlow.Wall.Diagonal.diagonal_wall`: under these generator hypotheses, if every ray
  is nonnegative and satisfies ∑_{i ∈ L} (ρ_e)_i ≤ ∑_{j ∈ R} (ρ_e)_j, J, L, R are pairwise
  disjoint and χ(δ_i) ≠ 1 for i ∈ J, then for the star of a tiling of the lifted map and
  ∂e := supp ρ_e,
  η Σ_∅ = η ∏_{i ∈ J} (1 + η χ(δ_i)/(1 − χ(δ_i))) Σ_J.

**Scope.** The factor Σ_J corresponds to Γ in (2), written as a sum over faces of the section.
The finite partial-fraction formula for Γ in the source is a written proof and is not proved
in Lean. As in `MacdonaldCrossingWall`, the identification of the star sum with the
restriction to the wall is the written Lemma `lem:Rbstar` of the manuscript.

**Sources.** Equation (2) of Theorem 1 in §1 of the note *Wall factorization on a single route
triangulation*, `bdd_route_walls.md`, on the unpushed branch `codex/bdd-circular-lattice`
(commit `b0e09dd`). On this branch the subsection "One integral triangulation" of §3, "Wall
restrictions", in `notes/inprogress/macdonald_flow_polytope/construction_record.md` records the
Lean results and states that the evaluation of Γ is not proved in Lean.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Wall

namespace Diagonal

open OpenCone
open Classical

variable {E I K : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I] [Field K]

/-- The support supp m of an integral margin m : I → ℤ, the set of coordinates where m is
positive. -/
def support (m : I → ℤ) := univ.filter fun i => 0 < m i

/-- The support weight w_J(S) on the coordinate section J: η^{|S|} if the set S of coordinates
is disjoint from J, and 0 otherwise. -/
def weight (η : K) (J S : Finset I) : K :=
  if Disjoint J S then η ^ S.card else 0

/-- The weighted indicator of the range of D on the section J: at a point m of the range it is
w_J(supp m), and it is 0 off the range. -/
def indicator (D : (E → ℕ) →+ (I → ℤ)) (η : K) (J : Finset I) (m : I → ℤ) : K :=
  if m ∈ Set.range D then weight η J (support m) else 0

/-- The map ∂ (`ends`) from labels to sets of coordinates is an incidence map for D: for every
amount vector a, supp(D a) is the union of the sets ∂e over the labels e ∈ supp a. -/
def Incidence (D : (E → ℕ) →+ (I → ℤ)) (ends : E → Finset I) : Prop :=
  ∀ a, support (D a) = (live a).biUnion ends

omit [DecidableEq E] in
/-- For a tiling A of D with incidence map ∂, the weighted indicator on the section J equals
∑_{S ∈ A} w_J(∂S) 𝟙_S, where 𝟙_S is the indicator of the open cone of S. -/
theorem indicator_eq {D : (E → ℕ) →+ (I → ℤ)} {A : Finset (Finset E)}
    {ends : E → Finset I} (hA : Tiling D A) (hi : Incidence D ends)
    (η : K) (J : Finset I) :
    indicator D η J = ∑ S ∈ A, weight η J (S.biUnion ends) • (cell D S : (I → ℤ) → K) := by
  ext m
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hm : m ∈ Set.range D
  · obtain ⟨a,rfl⟩ := hm
    obtain ⟨b,hb,he⟩ := hA.cover a
    rw [← he, hA.eval_cell (fun S => weight η J (S.biUnion ends)) hb]
    simp [indicator, hi b]
  · have hz (S : Finset E) : ¬ Member D S m := by
      rintro ⟨a,_,he⟩
      exact hm ⟨a,he⟩
    simp [indicator, hm, cell, hz]

/-- The coordinate i is free for D: every point of the range has m_i ≥ 0, and m − δ_i lies in the
range exactly when m lies in the range and m_i > 0. Subtracting the unit vector δ_i then tests
only the nonnegativity of coordinate i. -/
def Free (D : (E → ℕ) →+ (I → ℤ)) (i : I) : Prop :=
  (∀ m ∈ Set.range D, 0 ≤ m i) ∧
    ∀ m, m - Pi.single i 1 ∈ Set.range D ↔ m ∈ Set.range D ∧ 0 < m i

omit [Fintype I] in
/-- If i lies neither in J nor in S, adding i to S multiplies the support weight on the section J
by η. -/
theorem weight_insert {i : I} {J S : Finset I} (hi : i ∉ J) (hs : i ∉ S) (η : K) :
    weight η J (insert i S) = η * weight η J S := by
  have eq : Disjoint J (insert i S) ↔ Disjoint J S := by
    simp [disjoint_insert_right, hi]
  unfold weight
  rw [if_congr eq (by rw [card_insert_of_notMem hs, pow_succ, mul_comm]) rfl]
  split <;> simp

omit [Fintype E] [DecidableEq E] in
/-- Let i be a free coordinate not in J. The weighted indicator on J minus its translate by δ_i
equals the weighted indicator on J ∪ {i} plus (η − 1) times the translate by δ_i of the
weighted indicator on J ∪ {i}. The difference is supported on the slices m_i = 0 and
m_i = 1. -/
theorem difference {D : (E → ℕ) →+ (I → ℤ)} {J : Finset I} {i : I}
    (hi : i ∉ J) (hf : Free D i) (η : K) :
    indicator D η J - shift (Pi.single i 1) (indicator D η J) =
      indicator D η (insert i J) +
        (η-1) • shift (Pi.single i 1) (indicator D η (insert i J)) := by
  ext m
  let y := m - Pi.single i (1 : ℤ)
  change indicator D η J m - indicator D η J y =
    indicator D η (insert i J) m + (η-1) * indicator D η (insert i J) y
  have hy : y ∈ Set.range D ↔ m ∈ Set.range D ∧ 0 < m i := hf.2 m
  by_cases hm : m ∈ Set.range D
  · by_cases hp : 0 < m i
    · have hym := hy.mpr ⟨hm,hp⟩
      have hm' : i ∈ support m := by simp [support,hp]
      have heq : support m = insert i (support y) := by
        ext j
        by_cases h : j = i
        · subst j
          simp [hm']
        · simp [support,y,h]
      by_cases hs : i ∈ support y
      · rw [insert_eq_of_mem hs] at heq
        simp [indicator, hm, hym, heq, weight, disjoint_insert_left, hs]
      · have hz : weight η (insert i J) (support y) = weight η J (support y) := by
          simp [weight, disjoint_insert_left, hs]
        have hz' : weight η (insert i J) (support m) = 0 := by
          simp [weight, disjoint_insert_left, hm']
        simp only [indicator, ite_eq_left hm, ite_eq_left hym, hz, hz', zero_add]
        rw [heq, weight_insert hi hs, sub_mul, one_mul]
    · have hn' : i ∉ support m := by simp [support,hp]
      have hno : y ∉ Set.range D := by simp [hy, hp]
      simp [indicator, hm, hno, weight, disjoint_insert_left, hn']
  · have hno : y ∉ Set.range D := by simp [hy, hm]
    simp [indicator, hm, hno]


/-- The restricted sum on the coordinate section J:
Σ_J := ∑_{S ∈ A} w_J(∂S) ∏_{e ∈ S} χ(ρ_e)/(1 − χ(ρ_e)). For J = ∅ and A the star of a tiling of
the lifted map, η Σ_∅ is the star sum with a factor η for each positive coordinate. For other J
only the faces with ∂S disjoint from J contribute. -/
def restricted (D : (E → ℕ) →+ (I → ℤ)) (ends : E → Finset I)
    (A : Finset (Finset E)) (χ : (I → ℤ) → K) (η : K) (J : Finset I) : K :=
  ∑ S ∈ A, weight η J (S.biUnion ends) *
    ∏ e ∈ S, χ (ray D e) / (1 - χ (ray D e))

/-- Extraction of the free window factors. Let A be a tiling of D with incidence map ∂, let χ be
a character with χ(0) = 1 and χ(ρ_e) ≠ 1 for every label e, and let J be a set of free
coordinates with χ(δ_i) ≠ 1 for i ∈ J. Then Σ_∅ = ∏_{i ∈ J} (1 + η χ(δ_i)/(1 − χ(δ_i))) · Σ_J.
The proof applies the evaluator of `MacdonaldFlow.Wall.OpenCone.exists_evaluator` to
`difference`, one free coordinate at a time. At a diagonal wall the points of the range that
vanish on J form the cone of the remaining margins with the inequality of (2). -/
theorem split_free {D : (E → ℕ) →+ (I → ℤ)} {A : Finset (Finset E)} {ends : E → Finset I}
    (hA : Tiling D A) (hi : Incidence D ends) (χ : (I → ℤ) → K)
    (h0 : χ 0 = 1) (hmul : ∀ a b, χ (a+b) = χ a * χ b)
    (hne : ∀ e, χ (ray D e) ≠ 1) (η : K)
    (J : Finset I) (hf : ∀ i ∈ J, Free D i) (hv : ∀ i ∈ J, χ (Pi.single i 1) ≠ 1) :
    restricted D ends A χ η ∅ =
      (∏ i ∈ J, (1 + η * χ (Pi.single i 1) / (1 - χ (Pi.single i 1)))) *
      restricted D ends A χ η J := by
  obtain ⟨L, hL⟩ := exists_evaluator D χ hmul univ (fun e _ => hne e)
  have eval (U : Finset I) (m : I → ℤ) :
      L (shift m (indicator D η U)) = χ m * restricted D ends A χ η U := by
    rw [indicator_eq hA hi, restricted, map_sum, map_sum, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [map_smul, map_smul, hL _ (subset_univ _) (hA.independent S hS), smul_eq_mul,
      mul_left_comm]
  have ev0 (U : Finset I) : L (indicator D η U) = restricted D ends A χ η U := by
    have he : shift (0 : I → ℤ) (indicator D η U) = indicator D η U := by
      ext m
      change indicator D η U (m-0) = _
      simp
    simpa only [he,h0,one_mul] using eval U 0
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i U hu ih =>
    have hn := sub_ne_zero.mpr (hv i (mem_insert_self i U)).symm
    have step := congrArg L (difference hu (hf i (mem_insert_self i U)) η)
    rw [map_sub, map_add, map_smul, eval, eval, ev0, ev0, smul_eq_mul] at step
    have eq : restricted D ends A χ η U =
        (1 + η * χ (Pi.single i 1) / (1 - χ (Pi.single i 1))) *
          restricted D ends A χ η (insert i U) := by
      field_simp
      linear_combination step
    rw [ih (fun j hj => hf j (mem_insert_of_mem hj)) (fun j hj => hv j (mem_insert_of_mem hj)),
      prod_insert hu, eq]
    ring

omit [Fintype E] [DecidableEq E] [Fintype I] in
/-- Suppose the range of D consists of the nonnegative m satisfying a condition G, and G is
unchanged by subtracting the unit vector δ_i. Then the coordinate i is free. The description of
the range is a hypothesis. -/
theorem free_of_constraint {D : (E → ℕ) →+ (I → ℤ)} (G : (I → ℤ) → Prop)
    (hr : ∀ m, m ∈ Set.range D ↔ (∀ k, 0 ≤ m k) ∧ G m)
    {i : I} (hg : ∀ m, G (m - Pi.single i 1) ↔ G m) : Free D i := by
  refine ⟨fun m hm => (hr m).mp hm |>.1 i, ?_⟩
  intro m
  rw [hr, hr, hg]
  constructor
  · rintro ⟨ha,hG⟩
    have hpos := ha i
    simp at hpos
    refine ⟨⟨fun k => ?_,hG⟩, by omega⟩
    by_cases h : k = i
    · subst k; omega
    · simpa [h] using ha k
  · rintro ⟨⟨ha,hG⟩, hpos⟩
    refine ⟨fun k => ?_,hG⟩
    by_cases h : k = i
    · subst k; simp; omega
    · simpa [h] using ha k

omit [DecidableEq E] [Fintype E] in
/-- Let L and R be disjoint sets of coordinates. Suppose δ_i lies in the range of D for every
i ∉ L and δ_i + δ_j lies in the range for every i ∈ L and j ∈ R. Then every nonnegative m with
∑_{i ∈ L} m_i ≤ ∑_{j ∈ R} m_j lies in the range of D. The proof subtracts a pair while some
coordinate in L is positive and a singleton otherwise. At a diagonal pivot the pairs are the
boxes of the opposite diagonal block. -/
theorem range_of_pairs (D : (E → ℕ) →+ (I → ℤ)) (L R : Finset I)
    (hdis : Disjoint L R)
    (hs : ∀ i ∉ L, (Pi.single i 1 : I → ℤ) ∈ Set.range D)
    (hp : ∀ i ∈ L, ∀ j ∈ R, (Pi.single i 1 + Pi.single j 1 : I → ℤ) ∈ Set.range D)
    (m : I → ℤ) (hn : ∀ i, 0 ≤ m i)
    (hle : (∑ i ∈ L, m i) ≤ ∑ i ∈ R, m i) : m ∈ Set.range D := by
  have zero : (0 : I → ℤ) ∈ Set.range D := ⟨0, map_zero D⟩
  have add {a b : I → ℤ} (ha : a ∈ Set.range D) (hb : b ∈ Set.range D) :
      a + b ∈ Set.range D := by
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x+y, map_add D _ _⟩
  generalize ht : (∑ i, m i).toNat = t
  induction t using Nat.strong_induction_on generalizing m with
  | h t ih =>
    by_cases hl : ∃ i ∈ L, 0 < m i
    · obtain ⟨i,hil,hmi⟩ := hl
      have hpos : 0 < ∑ j ∈ R, m j :=
        lt_of_lt_of_le (sum_pos' (fun k _ => hn k) ⟨i,hil,hmi⟩) hle
      have hex : ∃ j ∈ R, 0 < m j := by
        by_contra! h
        exact hpos.not_ge (sum_nonpos h)
      obtain ⟨j,hjr,hmj⟩ := hex
      have hij : i ≠ j := fun he => disjoint_left.mp hdis hil (he.symm ▸ hjr)
      have hir : i ∉ R := disjoint_left.mp hdis hil
      have hjl : j ∉ L := disjoint_right.mp hdis hjr
      let b : I → ℤ := Pi.single i 1 + Pi.single j 1
      have hn' (k : I) : 0 ≤ (m - b) k := by
        by_cases h : k = i
        · subst k; simp [b, hij]; omega
        by_cases h' : k = j
        · subst k; simp [b, Ne.symm hij]; omega
        simpa [b, h, h'] using hn k
      have hle' : (∑ k ∈ L, (m-b) k) ≤ ∑ k ∈ R, (m-b) k := by
        simp [b, Pi.single_apply, sum_sub_distrib, sum_add_distrib, hil, hjr, hir, hjl]
        omega
      have lt : (∑ k, (m-b) k).toNat < t := by
        have ht' := sum_nonneg (s := univ) (fun k _ => hn' k)
        simp [b, Pi.single_apply, sum_sub_distrib, sum_add_distrib] at ht' ⊢
        omega
      have h := add (ih _ lt (m-b) hn' hle' rfl) (hp i hil j hjr)
      exact sub_add_cancel m b ▸ h
    · have hz (i : I) (hi : i ∈ L) : m i = 0 :=
        le_antisymm (not_lt.mp fun h => hl ⟨i,hi,h⟩) (hn i)
      by_cases hpos : ∃ i, 0 < m i
      · obtain ⟨i,hmi⟩ := hpos
        have hil : i ∉ L := fun h => (hz i h).not_gt hmi
        let b : I → ℤ := Pi.single i 1
        have hn' (k : I) : 0 ≤ (m - b) k := by
          by_cases h : k = i
          · subst k; simp [b]; omega
          simpa [b,h] using hn k
        have hle' : (∑ k ∈ L, (m-b) k) ≤ ∑ k ∈ R, (m-b) k := by
          rw [sum_eq_zero (fun k hk => show (m-b) k = 0 by
            have hk' : k ≠ i := fun he => hil (he ▸ hk)
            simp [b,hk',hz k hk])]
          exact sum_nonneg fun k _ => hn' k
        have lt : (∑ k, (m-b) k).toNat < t := by
          have ht' := sum_nonneg (s := univ) (fun k _ => hn' k)
          simp [b, Pi.single_apply, sum_sub_distrib] at ht' ⊢
          omega
        have h := add (ih _ lt (m-b) hn' hle' rfl) (hs i hil)
        exact sub_add_cancel m b ▸ h
      · have eq : m = 0 := funext fun i =>
          le_antisymm (not_lt.mp fun h => hpos ⟨i,h⟩) (hn i)
        rw [eq]
        exact zero

omit [Fintype I] [DecidableEq I] in
/-- D a = ∑_e a_e ρ_e, the sum over the labels e of the amount a_e times the ray ρ_e. -/
theorem expand (D : (E → ℕ) →+ (I → ℤ)) (a : E → ℕ) :
    D a = ∑ e, a e • ray D e := by
  have he : ∑ e, a e • (Pi.single e 1 : E → ℕ) = a := by
    ext e
    simp [sum_apply, Pi.single_apply]
  conv_lhs => rhs; rw [← he]
  rw [map_sum]
  exact sum_congr rfl fun e _ => map_nsmul D _ _

/-- If every ray of D is nonnegative, the supports of the rays form an incidence map for D: the
support of D a is the union of the supports of the rays in the support of a. -/
theorem incidence_of_nonneg (D : (E → ℕ) →+ (I → ℤ)) (hn : ∀ e i, 0 ≤ ray D e i) :
    Incidence D (fun e => support (ray D e)) := by
  intro a
  rw [expand]
  ext i
  simp only [support, mem_filter, mem_univ, true_and, sum_apply, Pi.smul_apply,
    mem_biUnion, mem_live]
  simp only [nsmul_eq_mul]
  have hh (e : E) : (0 : ℤ) ≤ ↑(a e) * ray D e i :=
    mul_nonneg (Int.natCast_nonneg _) (hn e i)
  constructor
  · intro hp
    by_contra h
    apply hp.ne'
    refine sum_eq_zero fun e _ => ?_
    by_cases he : a e = 0
    · simp [he]
    have hz : ray D e i = 0 :=
      le_antisymm (not_lt.mp fun hi => h ⟨e,he,hi⟩) (hn e i)
    rw [hz, mul_zero]
  · rintro ⟨e, he, hpos⟩
    exact sum_pos' (fun e _ => hh e) ⟨e, mem_univ _, mul_pos (by exact_mod_cast Nat.pos_of_ne_zero he) hpos⟩

omit [Fintype I] [DecidableEq I] in
/-- If every ray of D satisfies ∑_{i ∈ L} (ρ_e)_i ≤ ∑_{j ∈ R} (ρ_e)_j, then so does every point
D a. -/
theorem inequality (D : (E → ℕ) →+ (I → ℤ)) (L R : Finset I)
    (hle : ∀ e, (∑ i ∈ L, ray D e i) ≤ ∑ i ∈ R, ray D e i) (a : E → ℕ) :
    (∑ i ∈ L, D a i) ≤ ∑ i ∈ R, D a i := by
  rw [expand]
  simp only [sum_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul]
  rw [sum_comm (s := L), sum_comm (s := R)]
  apply sum_le_sum
  intro e _
  rw [← mul_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (hle e) (Int.natCast_nonneg _)

/-- The diagonal wall (2) in projected coordinates. Let A be a tiling of the lifted map of D with
an additive correction (`liftMap D off`), let χ be a character with χ(0) = 1 and χ(ρ_e) ≠ 1,
and let J, L and R be pairwise disjoint sets of coordinates. Assume that every ray is
nonnegative and satisfies ∑_{i ∈ L} (ρ_e)_i ≤ ∑_{j ∈ R} (ρ_e)_j, that δ_i lies in the range of
D for i ∉ L and δ_i + δ_j for i ∈ L and j ∈ R, and that χ(δ_i) ≠ 1 for i ∈ J. Let Σ_J be the
restricted sum over the star of A with ∂e := supp ρ_e. Then
η Σ_∅ = η ∏_{i ∈ J} (1 + η χ(δ_i)/(1 − χ(δ_i))) Σ_J. The hypotheses make the range of D the
cone of nonnegative m with ∑_{i ∈ L} m_i ≤ ∑_{j ∈ R} m_j, so the coordinates in J are free and
`split_free` applies. The last factor is Γ of (2) written as a sum over faces. Its evaluation
is not part of this statement. -/
theorem diagonal_wall {D : (E → ℕ) →+ (I → ℤ)} {A : Finset (Finset (Option E))}
    {off : (E → ℕ) →+ ℕ} (hA : Tiling (liftMap D off) A)
    (χ : (I → ℤ) → K) (h0 : χ 0 = 1) (hmul : ∀ a b, χ (a+b) = χ a * χ b)
    (hne : ∀ e, χ (ray D e) ≠ 1) (η : K)
    (J L R : Finset I) (hl : Disjoint J L) (hR : Disjoint J R)
    (hdis : Disjoint L R) (hn : ∀ e i, 0 ≤ ray D e i)
    (hle : ∀ e, (∑ i ∈ L, ray D e i) ≤ ∑ i ∈ R, ray D e i)
    (hs : ∀ i ∉ L, (Pi.single i 1 : I → ℤ) ∈ Set.range D)
    (hp : ∀ i ∈ L, ∀ j ∈ R, (Pi.single i 1 + Pi.single j 1 : I → ℤ) ∈ Set.range D)
    (hv : ∀ i ∈ J, χ (Pi.single i 1) ≠ 1) :
    let ends := fun e => support (ray D e)
    η * restricted D ends (OpenCone.star A) χ η ∅ =
      η * (∏ i ∈ J, (1 + η * χ (Pi.single i 1) / (1 - χ (Pi.single i 1)))) *
      restricted D ends (OpenCone.star A) χ η J := by
  have hi := incidence_of_nonneg D hn
  have hr (m : I → ℤ) :
      m ∈ Set.range D ↔ (∀ k, 0 ≤ m k) ∧ (∑ i ∈ L, m i) ≤ ∑ i ∈ R, m i := by
    constructor
    · rintro ⟨a,rfl⟩
      refine ⟨fun k => ?_, inequality D L R hle a⟩
      rw [expand, sum_apply]
      exact sum_nonneg fun e _ => nsmul_nonneg (hn e k) _
    · exact fun h => range_of_pairs D L R hdis hs hp m h.1 h.2
  dsimp only
  have hf (i : I) (hi : i ∈ J) : Free D i := by
    apply free_of_constraint (fun m => (∑ j ∈ L, m j) ≤ ∑ j ∈ R, m j) hr
    intro m
    have eq (U : Finset I) (hu : Disjoint J U) :
        (∑ j ∈ U, (m - (Pi.single i 1 : I → ℤ) : I → ℤ) j) = ∑ j ∈ U, m j := by
      refine sum_congr rfl fun j hj => ?_
      have hj' : j ≠ i := fun h => disjoint_left.mp hu hi (h ▸ hj)
      simp [hj']
    rw [eq L hl, eq R hR]
  rw [split_free hA.star hi χ h0 hmul hne η J hf hv, mul_assoc]

end Diagonal

end MacdonaldFlow.Wall
