import StanleyConj.JackOrbitSquarefree

/-!
# Hook comparison for the increasing rearrangement

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), proof of Theorem 4.8, pp.
9–10. Stable sorting matches each lower hook away from the end of a row of `λ` with the
twisted hook one column to its right in the increasing rearrangement. Row ends contribute the
factorials of the positive part multiplicities. We include the zero rows to count the full
stabilizer.
-/

noncomputable section
open scoped Classical
open KnopInterp KnopTopPart JackLimit MvPolynomial Finset
namespace SymFun.KnopSahi
variable {n : ℕ} {a : Fin n → ℕ} {lam : YoungDiagram}

/-- In a finite ordered set the product of the sizes of all final segments
starting at an element of the set is the factorial of its cardinality. -/
private theorem segment_prod (s : Finset (Fin n)) :
    ∏ i ∈ s, #(s.filter fun j => i ≤ j) = s.card.factorial := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert i s hi ih =>
    have hn : i ∉ s := fun h => (hi i h).false
    rw [prod_insert hn, card_insert_of_notMem hn, Nat.factorial_succ, ← ih,
      filter_true_of_mem (s := insert i s) (p := fun j => i ≤ j) (by
        intro j hj
        rcases mem_insert.mp hj with rfl|h
        · exact le_rfl
        · exact (hi j h).le),card_insert_of_notMem hn]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [filter_insert, if_neg (hi j hj).not_ge]

/-- Number of equal rows weakly below i, including the row itself. -/
def multiplicityBelow (a : Fin n → ℕ) (i : Fin n) : ℕ :=
  #(univ.filter fun j => a j = a i ∧ i ≤ j)

/-- Each block of equal rows contributes a factorial to the sorting stabilizer. -/
private theorem mult_prod (a : Fin n → ℕ) (k : ℕ) :
    ∏ i : Fin n with a i = k, multiplicityBelow a i =
      (Fintype.card {i // a i = k}).factorial := by
  rw [Fintype.card_subtype, ← segment_prod]
  refine prod_congr rfl fun i hi => ?_
  rw [multiplicityBelow,(mem_filter.mp hi).2,filter_filter]

/-- The number of distinct rearrangements of `a` times the product of factorials of row
multiplicities is `n!`. The stabilizer includes permutations of the zero rows. -/
theorem orbit_count (a : Fin n → ℕ) :
    (orbitFin a).card * ∏ i, multiplicityBelow a i = n.factorial := by
  let S := {p : Equiv.Perm (Fin n) // a ∘ p = a}
  have hs : ∏ i, multiplicityBelow a i = Fintype.card S := by
    rw [← prod_fiberwise_of_maps_to (s := univ) (t := univ.image a) (g := a)
      (fun i hi => mem_image_of_mem _ hi),DomMulAct.stabilizer_card' a]
    exact prod_congr rfl fun k _ => mult_prod a k
  have hp (b : ↥(orbitFin a)) : ∃ p : Equiv.Perm (Fin n), b.val = a ∘ p := mem_orbitFin.mp b.prop
  choose p hp using hp
  let f : ↥(orbitFin a) × S → Equiv.Perm (Fin n) := fun x => x.2.val * p x.1
  have hf (b : ↥(orbitFin a)) (s : S) : a ∘ f (b,s) = b.val := by
    change (a ∘ s.val) ∘ p b = b.val
    rw [s.prop,← hp b]
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨b,s⟩ ⟨c,t⟩ e
      have he : b = c := Subtype.ext ((hf b s).symm.trans ((congrArg (fun q : Equiv.Perm (Fin n) => a ∘ q) e).trans (hf c t)))
      subst c
      exact Prod.ext rfl (Subtype.ext (mul_right_cancel e))
    · intro q
      let b : ↥(orbitFin a) := ⟨a ∘ q,mem_orbitFin.mpr ⟨q,rfl⟩⟩
      have he : a ∘ (q * (p b)⁻¹) = a := by
        change b.val ∘ (p b).symm = a
        rw [hp b]
        funext i
        simp
      exact ⟨(b,⟨_,he⟩),inv_mul_cancel_right q (p b)⟩
  rw [hs]
  simpa [Fintype.card_perm] using Fintype.card_congr (Equiv.ofBijective f hb)

/-- In column j of the sorted diagram, the leg plus one counts the rows
that reach j and follow the current row in stable decreasing order, including
the current row itself. For the increasing composition the earlier rows have
weakly smaller length. -/
private theorem leg_count (ha : Monotone a) (hl : lam.length ≤ n)
    (hs : sortC a = ydFun n lam) (i : Fin n) {j : ℕ} (hj : j < a i) :
    lam.leg ((kPerm a i).val,j) + 1 =
      ∑ k, if (k < i ∧ j < a k ∧ a k < a i) ∨ (i ≤ k ∧ a k = a i) then 1 else 0 := by
  have hc : lam.colLen j = ∑ k, if j < a k then 1 else 0 := by
    rw [← colLenF_ydFun hl, ← hs, colLenF, ← Equiv.sum_comp (kPerm a)]
    exact sum_congr rfl fun k _ => by rw [show sortC a (kPerm a k) = a k from
      congrFun (sortC_comp_kPerm a) k]
  have he : lam.colLen j = kIdx a i +
      ∑ k, if (k < i ∧ j < a k ∧ a k < a i) ∨ (i ≤ k ∧ a k = a i) then 1 else 0 := by
    rw [hc,kIdx,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy i k with h|rfl|h
    · have := ha h.le
      split_ifs <;> omega
    · split_ifs <;> omega
    · have := ha h.le
      split_ifs <;> omega
  have hrow : lam.rowLen (kPerm a i) = a i := by
    change ydFun n lam (kPerm a i) = a i
    rw [← hs]
    exact congrFun (sortC_comp_kPerm a) i
  have ht : kIdx a i < lam.colLen j := YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (hrow.symm ▸ hj))
  simp only [YoungDiagram.leg,kPerm_val]
  omega

/-- Stable sorting matches a nonterminal lower hook with the twisted
hook one column to its right in the increasing shape. -/
private theorem lower_next (ha : Monotone a) (hl : lam.length ≤ n)
    (hs : sortC a = ydFun n lam) (i : Fin n) {j : ℕ} (hj : j+1 < a i) :
    jackLower jackAlpha lam ((kPerm a i).val,j) = hook a i (j+1) := by
  have hl' : lam.leg ((kPerm a i).val,j) = ∑ k, legTerm a i (j+1) k := by
    apply Nat.add_right_cancel (m := 1)
    rw [leg_count ha hl hs i (by omega)]
    conv_rhs =>
      rhs
      rw [show (1 : ℕ) = ∑ k : Fin n, if i = k then 1 else 0 by simp]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    unfold legTerm
    rcases lt_trichotomy i k with h|rfl|h
    · have := ha h.le
      split_ifs <;> omega
    · split_ifs <;> omega
    · have := ha h.le
      split_ifs <;> omega
  have hrow : lam.rowLen (kPerm a i) = a i :=
    congrFun (by rw [← hs]; exact sortC_comp_kPerm a : ydFun n lam ∘ kPerm a = a) i
  simp only [jackLower,YoungDiagram.arm,hl',hrow,hook, Nat.sub_sub]
  ring

/-- The lower hook at the end of a row is the number of equal rows weakly
below it. Its arm is zero. -/
private theorem lower_end (ha : Monotone a) (hl : lam.length ≤ n)
    (hs : sortC a = ydFun n lam) (i : Fin n) {j : ℕ} (hj : a i = j+1) :
    jackLower jackAlpha lam ((kPerm a i).val,j) = multiplicityBelow a i := by
  have hrow : lam.rowLen (kPerm a i) = a i :=
    congrFun (by rw [← hs]; exact sortC_comp_kPerm a : ydFun n lam ∘ kPerm a = a) i
  have he : lam.leg ((kPerm a i).val,j) + 1 = multiplicityBelow a i := by
    rw [leg_count ha hl hs i (by omega),multiplicityBelow, sum_boole, Nat.cast_id]
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and, hj]
    omega
  simp only [jackLower,YoungDiagram.arm,hrow,hj,Nat.add_sub_cancel_left, Nat.sub_self,
    Nat.cast_zero, zero_mul,add_zero, ← Nat.cast_succ]
  exact congrArg Nat.cast he

/-- Comparison of the hook products in one row, with the zero row contributing
its multiplicity on both sides. -/
private theorem hook_row (ha : Monotone a) (hl : lam.length ≤ n)
    (hs : sortC a = ydFun n lam) (i : Fin n) :
    (∏ j ∈ range (a i), jackLower jackAlpha lam ((kPerm a i).val,j)) *
      (if a i = 0 then (multiplicityBelow a i : K) else 1) =
      (∏ j ∈ range (a i), if j = 0 then (1 : K) else hook a i j) * multiplicityBelow a i := by
  cases h : a i with
  | zero => simp
  | succ j =>
    rw [prod_range_succ,prod_range_succ' (fun j => if j = 0 then (1 : K) else hook a i j),
      lower_end ha hl hs i h,if_neg (Nat.succ_ne_zero _),mul_one,if_pos rfl,mul_one]
    congr 1
    refine prod_congr rfl fun k hk => ?_
    rw [if_neg (Nat.succ_ne_zero _),lower_next ha hl hs i (by have := mem_range.mp hk; omega)]

/-- Let `a` be weakly increasing and sort to `λ` padded to `n` rows. The lower hook product of
`λ`, times the factorial of the number of empty rows, equals the product of the twisted hooks
outside the first column of `a` times the stabilizer order. Including the zero rows gives the
factor needed in `orbit_count`. -/
theorem hook_comparison (ha : Monotone a) (hl : lam.length ≤ n)
    (hs : sortC a = ydFun n lam) :
    jackC jackAlpha lam * (Fintype.card (EmptyRow a)).factorial =
      restHooks a * (∏ i, multiplicityBelow a i : ℕ) := by
  have hrow (i : Fin n) : lam.rowLen (kPerm a i) = a i :=
    congrFun (by rw [← hs]; exact sortC_comp_kPerm a : ydFun n lam ∘ kPerm a = a) i
  have hj : jackC jackAlpha lam =
      ∏ i : Fin n, ∏ j ∈ range (a i), jackLower jackAlpha lam ((kPerm a i).val,j) := by
    rw [jackC,prod_cells]
    let f := fun i => ∏ j ∈ range (lam.rowLen i), jackLower jackAlpha lam (i,j)
    have he : ∏ i ∈ range lam.length, f i = ∏ i ∈ range n, f i := by
      apply prod_subset (range_subset_range.mpr hl)
      intro i _ hi
      simp [f,YoungDiagram.rowLen_eq_zero_of_length_le (not_lt.mp (mt mem_range.mpr hi))]
    rw [he,← Fin.prod_univ_eq_prod_range, ← Equiv.prod_comp (kPerm a)]
    simp only [f,hrow]
  rw [hj,← mult_prod a 0, Nat.cast_prod,
    prod_filter, ← prod_mul_distrib, restHooks, Fintype.prod_sigma, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_eq_prod_range (fun j => if j = 0 then (1 : K) else hook a i j)]
  exact hook_row ha hl hs i

end SymFun.KnopSahi
