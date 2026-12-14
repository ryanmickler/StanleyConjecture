import StanleyConj.Gr36Slots
import StanleyConj.Gr36FreeSteps

/-!
# Leading terms of the second and third matrices for the Plücker cone

This module turns the finite checks of `Gr36Slots` into pair lists for the second and third
matrices of a resolution of a module of rank one, and shows that at most eight leading terms of
the third matrix lie in each position. With `Gr36.Schreyer.IsGroebnerBasis.freeSteps` this gives nine
free modules after the first matrix (`Gr36.LengthTen.InsideLe.nine_steps`). It is the conversion step
in `notes/inprogress/macdonald_flow_polytope/plucker_resolution.md`, §2 (the paragraph on the
slot table). The notation is that of `Gr36Schreyer`, `Gr36Lift`, `Gr36FreeSteps` and
`Gr36Slots`.

**Notation.**
* The terms u_j = (∗, x^{e_j}), j < 35, are leading terms in a free module of rank one with
  basis index ∗, numbered by the positions of `Gr36Slots`. E(j), P(j, k) and the containment
  check C(a; i, j, k) are as in `Gr36Slots`. The terms u satisfy the *inside condition*
  (`Gr36.LengthTen.InsideLe u`) when each positive check C(a; i, j, k) gives
  e_a ≤ lcm(e_i, e_j, e_k), where lcm is the componentwise maximum.
* A *slot* (`Gr36.LengthTen.Slot`) is a used entry (j, k) of the slot table, with row j and
  number k. Slots are ordered by row, then by number.
* The term s_p (`Gr36.LengthTen.second u p`) of the slot p = (j, k) is the pair lead
  (j, lcm(u_i, u_j)/u_j) with i = P(j, k). These are the proposed leading terms of the second
  matrix, and the position of each is its row j.
* The *retained pairs* (`Gr36.LengthTen.LastPairs`) are the pairs of slots p < q in the same row
  with number of p below 8. Only the pair of slots 8 and 9 of a row is left out. For a retained
  pair, t_{p,q} (`Gr36.LengthTen.third u`) is its pair lead for the terms s. These are the
  proposed leading terms of the third matrix.

**Main results.**
* `Gr36.LengthTen.InsideLe.second_list`: under the inside condition, the terms s_p form a pair
  list for u, by `first_pass`.
* `Gr36.LengthTen.InsideLe.third_list`: under the inside condition, the terms t_{p,q} form a pair
  list for the terms s_p, by `second_pass`.
* `Gr36.LengthTen.third_bounded`: at most eight of the terms t_{p,q} lie over each slot.
* `Gr36.LengthTen.InsideLe.nine_steps`: if the 35 columns of a matrix into a module of rank one are
  homogeneous, with leading terms u forming a Gröbner basis, and u satisfies the inside
  condition, then the kernel of the matrix has a graded free resolution by nine finite free
  modules.

**Sources.** `plucker_resolution.md`, §2.
-/

noncomputable section
open Gr36.Schreyer Finset

namespace Gr36.LengthTen

variable {σ : Type} {u : Fin 35 → Term σ Unit}

/-- The inside condition: whenever the check C(a; i, j, k) holds, the exponent of u_a is at most
the componentwise maximum of the exponents of u_i, u_j and u_k. Some of i, j, k may
coincide. -/
def InsideLe (u : Fin 35 → Term σ Unit) : Prop :=
  ∀ a i j k, inside a i j k = true → (u a).2 ≤ ((u i).2 ⊔ (u j).2) ⊔ (u k).2

/-- A used slot of the table: a pair (j, k) with P(j, k) < j, ordered lexicographically by the
row j and then the number k. -/
abbrev Slot := {p : Fin 35 ×ₗ Fin 10 // prev (ofLex p).1 (ofLex p).2 < (ofLex p).1}

/-- The row j of a slot, the later column of its pair. -/
def row (p : Slot) : Fin 35 := (ofLex p.val).1

/-- The number k of a slot within its row. -/
def num (p : Slot) : Fin 10 := (ofLex p.val).2

/-- A slot is determined by its row and its number. -/
theorem slot_ext {p q : Slot} (hr : row p = row q) (hn : num p = num q) : p = q :=
  Subtype.ext (ofLex.injective (Prod.ext hr hn))

/-- Two slots in the same row compare as their numbers. -/
theorem slot_lt {p q : Slot} (hr : row p = row q) : p < q ↔ num p < num q := by
  change toLex (row p, num p) < toLex (row q, num q) ↔ _
  simp only [Prod.Lex.toLex_lt_toLex, hr, lt_self_iff_false, false_or, true_and]

/-- The pair lead s_p of the slot p = (j, k): the term (j, lcm(u_i, u_j)/u_j) with i = P(j, k).
Its position is the column j. -/
def second (u : Fin 35 → Term σ Unit) (p : Slot) : Term σ (Fin 35) :=
  pairLead u (prev (row p) (num p)) (row p)

/-- Under the inside condition, the pair leads s_p of the used slots form a pair list for u.
Every pair is covered by `first_pass`. -/
theorem InsideLe.second_list (h : InsideLe u) : PairList u (second u) := by
  constructor
  · intro i j hij _
    obtain ⟨k,hk,hc⟩ := first_pass j i hij
    refine ⟨⟨toLex (j,k),hk⟩, rfl, ?_⟩
    have ht := h _ _ _ _ hc
    rw [sup_assoc, sup_idem] at ht
    exact tsub_le_tsub_right (sup_le ht le_sup_right) (u j).2
  · exact fun p => ⟨_,_,p.property,Subsingleton.elim _ _,rfl⟩

/-- The retained pairs: the pairs of slots p < q in the same row whose earlier slot p has number
less than 8. Only the pair of slots 8 and 9 of a row is left out. -/
abbrev LastPairs := {p : Slot × Slot // p.1 < p.2 ∧ row p.1 = row p.2 ∧ num p.1 < 8}

/-- The pair lead t_{p,q}, for the terms s, of a retained pair p < q. These are the proposed
leading terms of the third matrix. -/
def third (u : Fin 35 → Term σ Unit) (p : LastPairs) :=
  pairLead (second u) p.val.1 p.val.2

/-- For exponent vectors with a ≤ (b ⊔ c) ⊔ d, where ⊔ is the componentwise maximum,
(a ⊔ d) − d ≤ ((b ⊔ d) − d) ⊔ ((c ⊔ d) − d). In terms of monomials: if a divides lcm(b, c, d),
then lcm(a, d)/d divides lcm(lcm(b, d)/d, lcm(c, d)/d). -/
theorem quotient_le {a b c d : σ →₀ ℕ} (h : a ≤ (b ⊔ c) ⊔ d) :
    (a ⊔ d) - d ≤ ((b ⊔ d) - d) ⊔ ((c ⊔ d) - d) := by
  apply tsub_le_iff_right.mpr
  apply (sup_le (h.trans le_rfl) (le_sup_right : d ≤ (b ⊔ c) ⊔ d)).trans
  refine sup_le (sup_le ?_ ?_) le_add_self
  · exact (le_sup_left.trans le_tsub_add).trans (add_le_add_left le_sup_left _)
  · exact (le_sup_left.trans le_tsub_add).trans (add_le_add_left le_sup_right _)

/-- Under the inside condition, the terms t_{p,q} form a pair list for the terms s_p. The
left-out pair of slots 8 and 9 of a row j is covered by the pair of slots 7 and 9, by
`second_pass` and `quotient_le`. -/
theorem InsideLe.third_list (h : InsideLe u) : PairList (second u) (third u) := by
  constructor
  · intro i j hij he
    change row i = row j at he
    by_cases hi : num i < 8
    · exact ⟨⟨(i,j),hij,he,hi⟩, rfl, le_rfl⟩
    have hn := (slot_lt he).mp hij
    have hi8 : num i = 8 := by omega
    have hj9 : num j = 9 := by omega
    have hu : prev (row j) 9 < row j := hj9 ▸ (show prev (row j) (num j) < row j from j.property)
    obtain ⟨h7, hc⟩ := second_pass _ hu
    let k : Slot := ⟨toLex (row j, 7), h7⟩
    have hk : num k < num j := by rw [hj9]; exact (by decide : (7 : Fin 10) < 9)
    have hkj : row k = row j := rfl
    let v : LastPairs := ⟨(k,j), (slot_lt hkj).mpr hk, hkj, (by decide : (7 : Fin 10) < 8)⟩
    suffices hs : (second u k).2 ≤ (second u i).2 ⊔ (second u j).2 by
      have hu' := tsub_le_tsub_right (sup_le hs le_sup_right) (second u j).2
      exact ⟨v, show j = j from rfl, hu'⟩
    have he7 : row k = row j := rfl
    have hk7 : num k = 7 := rfl
    simp only [second, pairLead, he7, hk7, he, hi8, hj9]
    exact quotient_le (h _ _ _ _ hc)
  · exact fun p => ⟨_,_,p.property.1,p.property.2.1,rfl⟩

/-- If a map f from the columns to {0, …, n − 1} is injective on the set of columns whose leading
terms share a position, then at most n leading terms lie in each position. -/
theorem bounded_of_label {I J : Type} [Fintype I] [DecidableEq J]
    {n : ℕ} (l : I → Term σ J) (f : I → Fin n)
    (hf : ∀ p q, (l p).1 = (l q).1 → f p = f q → p = q) : Bounded l n := by
  intro j
  apply le_trans (b := (univ : Finset (Fin n)).card) _ (by simp)
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro p hp q hq h
  exact hf p q ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h

/-- At most eight of the terms t_{p,q} lie over each slot: a pair over the later slot q is
determined by the number of its earlier slot, which is less than 8. -/
theorem third_bounded (u : Fin 35 → Term σ Unit) : Bounded (third u) 8 := by
  let f (p : LastPairs) : Fin 8 := ⟨(num p.val.1).val,p.property.2.2⟩
  refine bounded_of_label (third u) f ?_
  intro p q e h
  change p.val.2 = q.val.2 at e
  have hr := p.property.2.1.trans ((congrArg row e).trans q.property.2.1.symm)
  have hh : num p.val.1 = num q.val.1 := Fin.ext (congrArg (@Fin.val 8) h)
  exact Subtype.ext (Prod.ext (slot_ext hr hh) e)

variable {K Γ W : Type} [Field K] [LinearOrder Γ] [WellFoundedLT Γ] [AddCommMonoid W]
  {o : TermOrder σ Unit Γ} {g : Fin 35 → Unit → MvPolynomial σ K}
  {w : σ → W} {b : Unit → W}

/-- Let the 35 columns of a matrix g into a free module of rank one be homogeneous, with leading
terms u forming a Gröbner basis, and let u satisfy the inside condition. Then the kernel of g
has a graded free resolution by nine finite free modules (`FreeSteps w 9`). The first is the
source of the lift f of the terms s_p, whose image is the kernel of g. The kernel of f is the
image of the lift of the terms t_{p,q}. The other eight modules come from
`Gr36.Schreyer.IsGroebnerBasis.freeSteps` applied to this lift, whose leading terms number at
most eight in each position (`third_bounded`). The first of these eight is its source. -/
theorem InsideLe.nine_steps (h : InsideLe u) (hb : IsGroebnerBasis o g u)
    (hg : ∀ i, Leads o (g i) (u i)) (hw : ∀ i, Pure w b (shifts w b u i) (g i)) :
    FreeSteps w 9 (shifts w b u) (LinearMap.ker (matrix g)) := by
  obtain ⟨f, he, hf, hfw, hfb⟩ := hb.lift_list hg hw h.second_list
  obtain ⟨d, hd, hdl, hdw, hdb⟩ := hfb.lift_list hf hfw h.third_list
  have e := Fintype.equivFin LastPairs
  let _ := LinearOrder.lift' e e.injective
  have ht := hdb.freeSteps hdl hdw (third_bounded u)
  rw [hd] at ht
  rw [FreeSteps]
  exact ⟨Slot, inferInstance, f, _, hfw, he, ht⟩

end Gr36.LengthTen
