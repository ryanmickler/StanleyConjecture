import StanleyConj.MacdonaldFlowShiftState

/-!
# Transport of the Pieri operators

On each diagram of the interval we use the indicator of its shift
vector, scaled by the boundary quotient. The horizontal difference
operator and the horizontal Pieri matrix agree on these functions.
The vertical Pieri vector is the terminal weight on the degree that
can be reached by the word.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

open Classical

variable {a : Fin (growingColumns ν lam) → ℕ}

/-- The function of a shift vector a supported on the state of σ.
Its value there is D_c(σ)/D_c(ν), with c the fixed growing alphabet
of λ ∖ ν. That ratio absorbs the boundary factors introduced by
`Step.shiftCoeff_eq`, so the coefficients on these functions are the
ordinary horizontal Pieri coefficients. -/
def indicator (ν lam σ : YoungDiagram) (a : Fin (growingColumns ν lam) → ℕ) : QQt :=
  if State ν lam a σ then boundary (column ν lam) σ / boundary (column ν lam) ν else 0

/-- For ν ⊆ σ, applying a degree-d shift to the indicator of σ gives the
sum of the indicators of all horizontal d-strip extensions ρ weighted
by their Pieri coefficients. A nonzero term recovers a valid step in
the fixed alphabet. Its normalization cancels by `Step.shiftCoeff_eq`.
The identity holds at every shift vector, even if it represents no
diagram. -/
theorem horizontal_indicator (hν : ν ≤ σ) (d : ℕ) (a : Fin (growingColumns ν lam) → ℕ) :
    pathSum (Xnode ν lam) (indicator ν lam σ) [d] a =
      ∑ ρ ∈ hStrips σ d, hPieriCoeff σ ρ * indicator ν lam ρ a := by
  simp only [pathSum]
  by_cases he : ∃ ρ ∈ hStrips σ d, State ν lam a ρ
  · obtain ⟨ρ, hr, ha⟩ := he
    obtain ⟨I, hi, hs, ht⟩ := ha.after hν hr
    rw [sum_eq_single_of_mem I hi, sum_eq_single_of_mem ρ hr]
    · rw [ha.shift ht, indicator, indicator, ite_eq_left hs, ite_eq_left ha]
      field_simp [boundary_ne]
    · intro τ _ hn
      rw [indicator, ite_eq_right (fun h => hn (State.unique h ha)), mul_zero]
    · intro J _ hn
      rw [indicator, ite_eq_right (fun h => hn (State.letters h hs)), mul_zero]
  · rw [sum_eq_zero, sum_eq_zero]
    · intro ρ hr
      rw [indicator, ite_eq_right (fun h => he ⟨ρ,hr,h⟩), mul_zero]
    · intro I hi
      by_cases ht : shiftCoeff (Xnode ν lam) a I = 0
      · exact mul_eq_zero_of_left ht _
      have hn : ¬ State ν lam (advance a I) σ := by
        intro hs
        obtain ⟨ρ, ha, hstep⟩ := hs.before ht
        exact he ⟨ρ, by rw [← (mem_powersetCard.mp hi).2]; exact hstep.mem, ha⟩
      rw [indicator, ite_eq_right hn, mul_zero]

/-- For ν ⊆ λ, suppose removing the total shift leaves |ν| + k cells.
Then the terminal product is the sum over vertical k-strips above ν
of their Pieri coefficients times the normalized state indicators.
At most one state contributes by `State.unique`. If none exists,
`exists_vertical_state` forces the product to vanish. -/
theorem vertical_indicator {k : ℕ} (h : ν ≤ lam) (ha : (∑ i, a i) + (ν.size + k) = lam.size) :
    stripProduct ν lam a = ∑ σ ∈ vStrips ν k, vPieriCoeff ν σ * indicator ν lam σ a := by
  by_cases he : ∃ σ ∈ vStrips ν k, State ν lam a σ
  · obtain ⟨σ, hs, hσ⟩ := he
    rw [sum_eq_single_of_mem σ hs]
    · rw [hσ.stripProduct (mem_filter.mp hs).2.2, indicator, ite_eq_left hσ]
    · intro τ _ hn
      rw [indicator, ite_eq_right (fun h => hn (State.unique h hσ)), mul_zero]
  · rw [sum_eq_zero]
    · by_contra hn
      obtain ⟨ρ, ht, hv⟩ := exists_vertical_state h hn
      apply he
      refine ⟨ρ, ?_, ht⟩
      rw [vStrips, mem_filter, PairForm.mem_partitionsOf]
      exact ⟨Nat.add_left_cancel (ht.size.trans ha.symm), ht.lower, hv⟩
    · intro σ hs
      rw [indicator, ite_eq_right (fun h => he ⟨σ,hs,h⟩), mul_zero]

/-- Selecting d columns increases the total shift by d. -/
theorem sum_advance (a : Fin n → ℕ) (I : Finset (Fin n)) :
    (∑ i, advance a I i) = (∑ i, a i) + I.card := by
  simp [advance, sum_add_distrib]

/-- To expand a suffix of a word it suffices to know an expansion on
the total degree reached after the prefix. This includes empty sums
when a letter is larger than the alphabet. -/
theorem pathSum_expand {α : Type*} (X : Fin n → QQt) (a : Fin n → ℕ)
    (w v : List ℕ) (F : (Fin n → ℕ) → QQt) (S : Finset α)
    (b : α → QQt) (G : α → (Fin n → ℕ) → QQt)
    (he : ∀ l : Fin n → ℕ, (∑ i, l i) = (∑ i, a i) + w.sum →
      pathSum X F v l = ∑ i ∈ S, b i * G i l) :
    pathSum X F (w ++ v) a = ∑ i ∈ S, b i * pathSum X (G i) w a := by
  induction w generalizing a with
  | nil => simpa only [List.nil_append, pathSum] using he a (by simp)
  | cons d w ih =>
    rw [List.cons_append, pathSum]
    have h (I : Finset (Fin n)) (hi : I ∈ univ.powersetCard d) :=
      ih (advance a I) (fun l hl => he l (by
        rw [hl, sum_advance, (mem_powersetCard.mp hi).2, List.sum_cons, add_assoc]))
    calc
      _ = ∑ I ∈ univ.powersetCard d,
          shiftCoeff X a I * ∑ i ∈ S, b i * pathSum X (G i) w (advance a I) :=
        sum_congr rfl fun I hi => by rw [h I hi]
      _ = _ := by
        simp only [mul_sum, pathSum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun I _ => mul_left_comm _ _ _
end MacdonaldFlow.Strip
