import StanleyConj.MacdonaldStarProjection
import Mathlib.Tactic.LinearCombination

/-!
# A diagonal restriction with a residual cone

*Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §1, equation (2).
At a diagonal pivot the quotient consists of the diagonal window
coordinates and the remaining margins subject to one inequality.
A finite difference in each free coordinate extracts its window
factor. The residual sum is the restriction to faces avoiding the
free coordinates. The proof allows any constraint on the other margins.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Wall

namespace Diagonal

open Cone
open Classical

variable {E I K : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I] [Field K]

/-- The positive entries of a margin. -/
def support (m : I → ℤ) := univ.filter fun i => 0 < m i

/-- The support weight on the face where coordinates in J are set to zero. -/
def weight (η : K) (J S : Finset I) : K :=
  if Disjoint J S then η ^ S.card else 0

/-- Extend the weighted count by zero away from the projected monoid. -/
def indicator (D : (E → ℕ) →+ (I → ℤ)) (η : K) (J : Finset I) (m : I → ℤ) : K :=
  if m ∈ Set.range D then weight η J (support m) else 0

/-- Incidence depends only on the positive rays. -/
def Incidence (D : (E → ℕ) →+ (I → ℤ)) (ends : E → Finset I) : Prop :=
  ∀ a, support (D a) = (live a).biUnion ends

omit [DecidableEq E] in
/-- The restricted margin function is the finite weighted sum of
open chambers. No summation over individual tables occurs. -/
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

/-- A coordinate is free when subtracting its unit vector only tests
its own nonnegativity. The other restrictions are unaffected. -/
def Free (D : (E → ℕ) →+ (I → ℤ)) (i : I) : Prop :=
  (∀ m ∈ Set.range D, 0 ≤ m i) ∧
    ∀ m, m - Pi.single i 1 ∈ Set.range D ↔ m ∈ Set.range D ∧ 0 < m i

omit [Fintype I] in
/-- Adding a new positive coordinate multiplies the support weight
by η, provided that the coordinate has not been set to zero. -/
theorem weight_insert {i : I} {J S : Finset I} (hi : i ∉ J) (hs : i ∉ S) (η : K) :
    weight η J (insert i S) = η * weight η J S := by
  have eq : Disjoint J (insert i S) ↔ Disjoint J S := by
    simp [disjoint_insert_right, hi]
  unfold weight
  rw [if_congr eq (by rw [card_insert_of_notMem hs, pow_succ, mul_comm]) rfl]
  split <;> simp

omit [Fintype E] [DecidableEq E] in
/-- The difference in one free coordinate has two possible nonzero
slices, at zero and at one. -/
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


/-- Sum of open cells on which all coordinates in J vanish. -/
def restricted (D : (E → ℕ) →+ (I → ℤ)) (ends : E → Finset I)
    (A : Finset (Finset E)) (χ : (I → ℤ) → K) (η : K) (J : Finset I) : K :=
  ∑ S ∈ A, weight η J (S.biUnion ends) *
    ∏ e ∈ S, χ (ray D e) / (1 - χ (ray D e))

/-- Extract all the free window factors, leaving the open faces on the
coordinate section J. At a diagonal wall this section is the cone of
the remaining margins with the single inequality of §1. -/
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
/-- Any coordinate omitted from a constraint on nonnegative margins is
free. The equality of ranges is a hypothesis on the projected graph. -/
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
/-- Realize every allowed integral margin from singleton rays outside
L and pairs joining L to R. In a diagonal projection the pairs are the
boxes of the opposite complete block. -/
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
/-- Expand the projected vector into the sum of the projected rays
with their integral multiplicities. -/
theorem expand (D : (E → ℕ) →+ (I → ℤ)) (a : E → ℕ) :
    D a = ∑ e, a e • ray D e := by
  have he : ∑ e, a e • (Pi.single e 1 : E → ℕ) = a := by
    ext e
    simp [sum_apply, Pi.single_apply]
  conv_lhs => rhs; rw [← he]
  rw [map_sum]
  exact sum_congr rfl fun e _ => map_nsmul D _ _

/-- With nonnegative projected rays the support is the union of their
positive coordinates, independently of the positive multiplicities. -/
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
/-- A linear inequality satisfied by all rays holds at all nonnegative
integral combinations of those rays. -/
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

/-- The diagonal wall (2) in projected coordinates. The coordinates in
J are the free diagonal window. The two lists L and R give the inequality
between the remaining margin totals. The last factor is Γ expressed
using the faces on the corresponding section. -/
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
    η * restricted D ends (Cone.star A) χ η ∅ =
      η * (∏ i ∈ J, (1 + η * χ (Pi.single i 1) / (1 - χ (Pi.single i 1)))) *
      restricted D ends (Cone.star A) χ η J := by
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
