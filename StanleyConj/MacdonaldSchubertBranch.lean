import StanleyConj.MacdonaldSchubertCrossing

/-!
# Inserting the last slot into the Hecke sum

The selected last slot contributes a main term and a correction for
each possible omitted letter. The latter combine by partial fractions.
-/

noncomputable section
open Finset
namespace SymFun.ColumnSplit.Schubert
variable {n : ℕ}

/-- The table of values associated to subsets of the alphabet. -/
abbrev Table (n : ℕ) := Finset (Fin n) → Localized n

/-- The terms resulting from moving the selected letter to the last
slot `z`, with `B` the unselected slots of the prefix. -/
def branch (D : Table n) (A B : Finset (Fin n)) (z : Fin n) : Localized n :=
  crossing {z} B * D (insert z A) +
    ∑ i ∈ B, crossing {i} (B.erase i) * (pair i z - scalar n macT) * D (insert i A)

/-- Insert a distinguished letter into a subset of prescribed size. -/
theorem sum_insert_slot {M : Type*} [AddCommMonoid M]
    (W : Finset (Fin n)) (j : ℕ) (f : Finset (Fin n) → Fin n → M) :
    ∑ A ∈ W.powersetCard j, ∑ i ∈ W \ A, f A i =
      ∑ J ∈ W.powersetCard (j+1), ∑ i ∈ J, f (J.erase i) i := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩)
    (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,i⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    exact ⟨⟨insert_subset h.2.1 h.1.1, by rw [card_insert_of_notMem h.2.2,h.1.2]⟩,
      mem_insert_self ..⟩
  · rintro ⟨J,i⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    exact ⟨⟨(erase_subset _ _).trans h.1.1, by rw [card_erase_of_mem h.2,h.1.2]; omega⟩,
      h.1.1 h.2, notMem_erase _ _⟩
  · rintro ⟨A,i⟩ h
    exact congrArg (fun B => Sigma.mk (β := fun _ : Finset (Fin n) => Fin n) B i)
      (erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2)
  · rintro ⟨J,i⟩ h
    exact congrArg (fun B => Sigma.mk (β := fun _ : Finset (Fin n) => Fin n) B i)
      (insert_erase (mem_sigma.mp h).2)
  · rintro ⟨A,i⟩ h
    exact congrArg (fun B => f B i) (erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2).symm

/-- Split a sum by whether the last slot is selected. -/
theorem sum_last_slot {M : Type*} [AddCommMonoid M]
    {W : Finset (Fin n)} {z : Fin n} (hz : z ∉ W) (j : ℕ) (f : Finset (Fin n) → M) :
    ∑ J ∈ (insert z W).powersetCard (j+1), f J =
      ∑ J ∈ W.powersetCard (j+1), f J + ∑ A ∈ W.powersetCard j, f (insert z A) := by
  rw [powersetCard_succ_insert hz, sum_union, sum_image]
  · intro A ha B hb he
    have ha' : z ∉ A := fun h => hz ((mem_powersetCard.mp ha).1 h)
    have hb' : z ∉ B := fun h => hz ((mem_powersetCard.mp hb).1 h)
    simpa only [erase_insert ha', erase_insert hb'] using congrArg (fun J => J.erase z) he
  · rw [disjoint_left]
    intro A ha hb
    obtain ⟨B,_,rfl⟩ := mem_image.mp hb
    exact hz ((mem_powersetCard.mp ha).1 (mem_insert_self ..))

/-- Weights on the subsets of the given prefix. -/
def weighted (D : Table n) (W : Finset (Fin n)) (j : ℕ) : Localized n :=
  ∑ J ∈ W.powersetCard j, crossing J (W \ J) * D J

/-- Weighted sums satisfy the last-slot recurrence of the normalized
shuffle words. The correction sums over the distinguished letter. -/
theorem weighted_succ (D : Table n) {W : Finset (Fin n)} {z : Fin n}
    (hz : z ∉ W) (j : ℕ) :
    weighted D (insert z W) (j+1) =
      scalar n macT ^ (j+1) * weighted D W (j+1) +
        weighted (fun A => branch D A (W \ A) z) W j := by
  simp only [weighted, sum_last_slot hz, branch, mul_add, mul_sum, sum_add_distrib]
  rw [sum_insert_slot, add_comm (∑ _ ∈ W.powersetCard j, _), ← add_assoc, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun J hJ => ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hJ
    have hnot : z ∉ J := fun h => hz (hs h)
    have hu : insert z W \ J = (W \ J) ∪ {z} := by grind
    rw [hu, crossing_right _ (by rw [disjoint_left]; grind), correction J hnot,
      hc, mul_add, add_mul, mul_sum, sum_mul]
    congr 1
    · ring
    refine sum_congr rfl fun i hi => ?_
    have hu' : W \ J.erase i = (W \ J) ∪ {i} := by grind
    have he : (W \ J.erase i).erase i = W \ J := by grind
    have hJ' : crossing J (W \ J) =
        crossing (J.erase i) (W \ J) * crossing {i} (W \ J) := by
      rw [← crossing_left (by rw [disjoint_left]; grind : Disjoint (J.erase i) {i}),
        show J.erase i ∪ {i} = J by grind]
    rw [he, hu', crossing_right _ (by rw [disjoint_left]; grind), insert_erase hi, hJ']
    ring
  · refine sum_congr rfl fun A ha => ?_
    have hs := (mem_powersetCard.mp ha).1
    have hnot : z ∉ A := fun h => hz (hs h)
    rw [show insert z W \ insert z A = W \ A by grind,
      show insert z A = A ∪ {z} by grind,
      crossing_left (by rw [disjoint_left]; grind : Disjoint A {z}), mul_assoc]

end SymFun.ColumnSplit.Schubert
