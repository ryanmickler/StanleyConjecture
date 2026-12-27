import StanleyConj.HookRibbonScaledProbePairs

/-!
# Explicit exponents of the span and gap ratios

Equation (10) of `notes/hook_family/scaled_dilation.md`. An inserted empty
column contributes mixed lower weights, whereas a widened span contributes
lower normal pairs. Each change is measured relative to the staircase, so
the initial arm sum cancels.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Finset UnionCorr UnionCorr.Window UnionCorr.StairTC UnionCorr.TanChar Geo Classical

variable {a b n k : ℕ} {e : Bool}

namespace Probe

/-- The only inactive cells are those in an inserted empty column.
When the new box belongs to a span, every input cell is active. -/
theorem inactive (hk : k ≤ n) :
    ((rows n k e).inner.cells.filter fun c =>
      ¬Active (rows n k e).inner (rows n k e).outer c) =
    if e then ∅ else (range k).image (fun i => (i,n-k+1)) := by
  ext c
  have hm : c ∈ (rows n k e).inner.cells ↔ c.2 < (rows n k e).inner.rowLen c.1 :=
    YoungDiagram.mem_iff_lt_rowLen
  rw [mem_filter, hm, row_length hk]
  constructor
  · rintro ⟨hc,h⟩
    have hr : ∃ x ∈ cells n k e, x.1 = c.1 := by
      refine ⟨(c.1,left n k c.1),?_,rfl⟩
      rw [cells,mem]
      have := e.toNat_le
      simp only [right,left] at hc ⊢
      split_ifs at * <;> omega
    have hn (j : ℕ) : (j,c.2) ∉ cells n k e :=
      fun he => h ⟨hr,(j,c.2),he,rfl⟩
    have ht : c.2 ≤ n := by unfold left at hc; split_ifs at hc <;> omega
    have heq : c.2 = n-k+1 := by
      rcases lt_trichotomy c.2 (n-k+1) with hl|hl|hl
      · exfalso
        apply hn (n-c.2)
        rw [cells,mem]
        have := e.toNat_le
        simp only [right,left]
        split_ifs <;> omega
      · exact hl
      · exfalso
        apply hn (n+1-c.2)
        rw [cells,mem]
        simp only [right,left]
        split_ifs <;> omega
    cases e with
    | true =>
      exfalso
      apply hn k
      rw [cells,mem,heq]
      simp [left,right,hk]
    | false =>
      rw [ite_eq_right (by decide : ¬false = true), mem_image]
      refine ⟨c.1,mem_range.mpr ?_,Prod.ext rfl heq.symm⟩
      unfold left at hc
      split_ifs at hc <;> omega
  · split
    · simp
    · rename_i he
      cases e <;> try contradiction
      rw [mem_image]
      rintro ⟨i,hi,rfl⟩
      rw [mem_range] at hi
      refine ⟨by simp only [left,ite_eq_left hi]; omega,?_⟩
      rintro ⟨_,x,hx,h⟩
      rw [mem] at hx
      simp only [right,left,Bool.toNat_false,add_zero] at hx
      change x.2 = n-k+1 at h
      split_ifs at hx <;> omega

/-- The inactive column has arms from 0 through `k-1`. Its lower
characters subtract their sum from the exterior exponent. -/
theorem inactive_change (hk : k ≤ n) :
    (∑ c ∈ (rows n k e).inner.cells.filter (fun c =>
      ¬Active (rows n k e).inner (rows n k e).outer c),
      ((c.2 : ℤ) + 1 - (rows n k e).inner.rowLen c.1)) =
      if e then 0 else -(k.choose 2 : ℤ) := by
  rw [inactive hk]
  cases e with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [sum_image]
    · have ht (j : ℕ) (hj : j ∈ range k) :
          ((n-k+1 : ℕ) : ℤ) + 1 - (rows n k false).inner.rowLen j = -(↑(k-1-j) : ℤ) := by
        rw [mem_range] at hj
        rw [row_length hk, left, ite_eq_left hj, Nat.cast_add, Nat.cast_sub hk, Nat.cast_add,
          Nat.cast_sub (by omega : j ≤ n), Nat.cast_sub (by omega : j ≤ k-1),
          Nat.cast_sub (by omega : 1 ≤ k)]
        omega
      simp only
      rw [sum_congr rfl ht, sum_neg_distrib, ← Nat.cast_sum, Nat.choose_two_right,
        ← sum_range_id, ← sum_range_reflect (fun j => j) k]
    · exact fun _ _ _ _ h => congrArg Prod.fst h

end Probe

/-- The exterior first exponent in terms of arms, mixed lower characters
and lower pairs. Neither string of hook normals changes this exponent. -/
theorem Diagram.first_eq (T : Diagram a b) :
    T.first = (armSum T.μ : ℤ) + (T.arm+1).choose 2 +
      ∑ c ∈ T.μ.cells.filter (fun c => ¬Active T.μ T.lam c),
        ((c.2 : ℤ) + 1 - T.μ.rowLen c.1) +
      ∑ z ∈ normalPairs T.μ T.lam,
        contribution (.q : Dir (a+b+1)) (wt2 1 1 + (cellWt z.1 - cellWt z.2)) := by
  let S := T.μ.cells.filter fun c => ¬Active T.μ T.lam c
  let f := contribution (.q : Dir (a+b+1))
  have hm : (∑ c ∈ S, f (mixL T.μ T.lam c)) + (∑ c ∈ S, f (mixU T.μ T.lam c)) =
      ∑ c ∈ S, ((c.2 : ℤ) + 1 - T.μ.rowLen c.1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    have hc' := (mem_filter.mp hc).1
    have h₁ := YoungDiagram.mem_iff_lt_colLen.mp hc'
    have h₂ := YoungDiagram.mem_iff_lt_colLen.mp (T.le hc')
    simp only [f,contribution,low,mixL,mixU,linear,wt2_e1,wt2_e2]
    split_ifs <;> omega
  have hu (i : ℕ) : f (wt2 ((i : ℤ)+1) 0) = 0 := by simp [f,contribution,low,wt2_e2]
  have hl (i : ℕ) : f (wt2 0 ((i : ℤ)+1)) = 0 := by simp [f,contribution,linear,wt2_e1]
  rw [Diagram.first, T.outside_multiset, unitDegree, Diagram.C, Diagram.hook, arm_hook,
    Nat.cast_add]
  simp only [hookNormalWts, ribbonNormalWts, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def]
  change _ + (((∑ i ∈ range T.arm, f (wt2 ((i : ℤ)+1) 0)) +
    ∑ i ∈ range T.leg, f (wt2 0 ((i : ℤ)+1))) +
    (((∑ c ∈ S, f (mixL T.μ T.lam c)) + ∑ c ∈ S, f (mixU T.μ T.lam c)) +
    ∑ z ∈ normalPairs T.μ T.lam, f (wt2 1 1 + (cellWt z.1 - cellWt z.2)))) = _
  simp only [hm, hu, hl, sum_const_zero, zero_add, add_assoc]
  rfl

/-- The baseline for the horizontal variations. -/
theorem first_base (a b : ℕ) :
    (base a b).first = (armSum (staircase (a+b)) : ℤ) + (a+1).choose 2 := by
  have hm : (base a b).μ = staircase (a+b) := stairs_inner _
  have hl : (base a b).lam = staircase (a+b+1) := stairs_outer _
  rw [Diagram.first, core_shift]
  simp only [unitDegree, linear, wt2_e1, sum_const_zero, add_zero, Diagram.C,
    Diagram.hook, Diagram.arm, hm, hl, skewHEdges_staircase, arm_hook, Nat.cast_add]

open Probe

/-- The changes in the two input arm sums and the two kinds of lower
normals account for the entire change of the exterior first exponent. -/
theorem first_change (T : Diagram a b) (hk : k ≤ a+b)
    (hm : T.μ = (rows (a+b) k e).inner) (hl : T.lam = (rows (a+b) k e).outer) :
    (base a b).first - T.first =
      if e then -(a+1 : ℤ) - k * ((a : ℤ) + b - k)
      else -(k : ℤ) * ((a : ℤ) + b + 1 - k) := by
  rw [first_base, Diagram.first_eq, Diagram.arm, hm, hl, edges hk, inactive_change hk,
    pair_change hk]
  have ha := arm_change (e := e) hk
  rw [Nat.cast_add] at ha
  have ht : 2 * (k.choose 2 : ℤ) + k = (k : ℤ) * k := by
    exact_mod_cast Circular.two_mul_choose_two_add k
  cases e with
  | false =>
    simp only [Bool.toNat_false, add_zero, Bool.false_eq_true, ite_false] at ha ⊢
    linarith
  | true =>
    simp only [Bool.toNat_true, ite_true, Nat.choose_succ_succ (a+1) 1,
      Nat.choose_succ_succ k 1, Nat.choose_one_right, Nat.cast_add, Nat.cast_one,
      show Nat.succ 1 = 2 by rfl]
    linarith

/-- **Span exponent of (10).** For `p = a+b+1` the ratio of span `i`
has common exponent `-(a+1)-i(p-1-i)`. -/
theorem ratioExponent_span (a b : ℕ) (i : Fin (a+b+1)) :
    ratioExponent a b (.span i) =
      -(a+1 : ℤ) - i.val * ((a : ℤ) + b - i.val) := by
  rw [Probe.exponent (widen (a := a) (b := b) i) rfl,
    first_change (e := true) (k := i.val) _ (by omega) rfl rfl, ite_eq_left rfl]

/-- **Gap exponent of (10).** There are `i+1` ribbons before the gap
and `p-i-1` ribbons after it. The common exponent is minus their product. -/
theorem ratioExponent_gap (a b : ℕ) (i : Fin (a+b+1)) (hi : i.val+1 < a+b+1) :
    ratioExponent a b (.gap i) =
      -((i.val : ℤ)+1) * ((a : ℤ) + b - i.val) := by
  rw [Probe.exponent (insertGap (a := a) (b := b) i) rfl,
    first_change (e := false) (k := i.val+1) _ (by omega) rfl rfl,
    ite_eq_right (by decide : ¬false = true), Nat.cast_add, Nat.cast_one]
  ring

/-- The variable type has a gap slot after the last ribbon. It is unused:
changing that slot leaves both diagrams of the staircase unchanged. The
two plane slots are also absent from the ratio vector. -/
theorem ratioExponent_unused (a b : ℕ) {v : HookVar (a+b+1)}
    (hv : v = .q ∨ v = .t ∨ v = .gap (Fin.last (a+b))) :
    ratioExponent a b v = 0 := by
  let S : Diagram a b := {
    base a b with
    x := Pi.single v 1
    diag := by
      intro i
      change a+b-i.val = a+b-i.val + (Pi.single v 1 : Profile (a+b+1)) (.span i) ∧ i.val = i.val+0
      rcases hv with rfl|rfl|rfl <;> simp
    gap := by
      intro i j he
      change a+b-i.val = a+b-j.val+1 + (Pi.single v 1 : Profile (a+b+1)) (.gap i) ∧ j.val = i.val+1+0
      have hi : i ≠ Fin.last (a+b) := by
        intro h
        rw [h,Fin.val_last] at he
        omega
      rcases hv with rfl|rfl|rfl <;> simp [hi] <;> omega }
  rw [Probe.exponent S rfl]
  exact sub_self _

end SymFun.HookRibbon.Scaled
