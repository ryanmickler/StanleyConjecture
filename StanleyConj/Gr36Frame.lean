import StanleyConj.Gr36Slots
import StanleyConj.Gr36FreeSteps

/-!
# Two lists of pairs for a length-ten free resolution

The hypothesis `InsideLe` interprets the checked finite variable labels
as divisibilities of monomials. We convert these into two successive
lists of Schreyer leads. The second list has at most eight terms over
each leading position. This allows the subsequent steps to use all pairs.
-/

noncomputable section
open Gr36.Schreyer Finset

namespace Gr36.Short

variable {σ : Type} {u : Fin 35 → Term σ Unit}

/-- Containment of the two variable labels implies divisibility by the
lcm, including when some of the three factors coincide. -/
def InsideLe (u : Fin 35 → Term σ Unit) : Prop :=
  ∀ a i j k, inside a i j k = true → (u a).2 ≤ ((u i).2 ⊔ (u j).2) ⊔ (u k).2

/-- Each selected slot is indexed first by its target, then by its
position in the row of the table. -/
abbrev Slot := {p : Fin 35 ×ₗ Fin 10 // prev (ofLex p).1 (ofLex p).2 < (ofLex p).1}

/-- Index of the later column in the selected pair. -/
def row (p : Slot) : Fin 35 := (ofLex p.val).1

/-- Index within the list of selected pairs over this column. -/
def num (p : Slot) : Fin 10 := (ofLex p.val).2

/-- A slot is determined by its row and number. -/
theorem slot_ext {p q : Slot} (hr : row p = row q) (hn : num p = num q) : p = q :=
  Subtype.ext (ofLex.injective (Prod.ext hr hn))

/-- Within a row the list is ordered by slot number. -/
theorem slot_lt {p q : Slot} (hr : row p = row q) : p < q ↔ num p < num q := by
  change toLex (row p, num p) < toLex (row q, num q) ↔ _
  simp only [Prod.Lex.toLex_lt_toLex, hr, lt_self_iff_false, false_or, true_and]

/-- The selected second leads, with the position of each relation given by
the later column of its pair. -/
def second (u : Fin 35 → Term σ Unit) (p : Slot) : Term σ (Fin 35) :=
  pairLead u (prev (row p) (num p)) (row p)

/-- The finite first pass covers every pair over the rank-one module. -/
theorem InsideLe.second_list (h : InsideLe u) : PairList u (second u) := by
  constructor
  · intro i j hij _
    obtain ⟨k,hk,hc⟩ := first_pass j i hij
    refine ⟨⟨toLex (j,k),hk⟩, rfl, ?_⟩
    have ht := h _ _ _ _ hc
    rw [sup_assoc, sup_idem] at ht
    exact tsub_le_tsub_right (sup_le ht le_sup_right) (u j).2
  · exact fun p => ⟨_,_,p.property,Subsingleton.elim _ _,rfl⟩

/-- The only pair we discard consists of slot 8 and slot 9 in one row.
All other ordered pairs have earlier slot number less than eight. -/
abbrev LastPairs := {p : Slot × Slot // p.1 < p.2 ∧ row p.1 = row p.2 ∧ num p.1 < 8}

/-- The third leads are the lcm quotients of these pairs. -/
def third (u : Fin 35 → Term σ Unit) (p : LastPairs) :=
  pairLead (second u) p.val.1 p.val.2

/-- Divisibility by the lcm of three labels implies the corresponding
divisibility after quotienting by the last one. -/
theorem quotient_le {a b c d : σ →₀ ℕ} (h : a ≤ (b ⊔ c) ⊔ d) :
    (a ⊔ d) - d ≤ ((b ⊔ d) - d) ⊔ ((c ⊔ d) - d) := by
  apply tsub_le_iff_right.mpr
  apply (sup_le (h.trans le_rfl) (le_sup_right : d ≤ (b ⊔ c) ⊔ d)).trans
  refine sup_le (sup_le ?_ ?_) le_add_self
  · exact (le_sup_left.trans le_tsub_add).trans (add_le_add_left le_sup_left _)
  · exact (le_sup_left.trans le_tsub_add).trans (add_le_add_left le_sup_right _)

/-- Slot 7 covers the discarded pair in every full row by the second
finite check. This proves coverage for the third differential. -/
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

/-- A labelling that is injective on each fibre bounds the number of
columns over a fixed position. -/
theorem bounded_of_label {I J : Type} [Fintype I] [DecidableEq J]
    {n : ℕ} (l : I → Term σ J) (f : I → Fin n)
    (hf : ∀ p q, (l p).1 = (l q).1 → f p = f q → p = q) : Bounded l n := by
  intro j
  apply le_trans (b := (univ : Finset (Fin n)).card) _ (by simp)
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro p hp q hq h
  exact hf p q ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h

/-- Each third lead over a fixed later slot is uniquely determined by
one of the first eight slots in its row. -/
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

/-- A Gröbner basis with the specified divisibilities has at most nine
further steps of syzygies. The first two are the listed lifts, the
remaining seven come from the decreasing multiplicity bound. -/
theorem InsideLe.nine_steps (h : InsideLe u) (hb : IsBasis o g u)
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

end Gr36.Short
