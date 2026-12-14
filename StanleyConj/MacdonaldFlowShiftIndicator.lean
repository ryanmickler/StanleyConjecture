import StanleyConj.MacdonaldFlowShiftState

/-!
# The difference operators on normalized state indicators

For a diagram σ with ν ⊆ σ ⊆ λ, the normalized indicator of σ is the function of shift vectors
that equals D_c(σ)/D_c(ν) at the vector representing σ and zero elsewhere
(`MacdonaldFlow.Strip.indicator`). This module proves that the difference operator D_d maps the
normalized indicator of σ to ∑_ρ φ_{ρ/σ} times the normalized indicator of ρ, summed over the
horizontal strips ρ/σ of size d (`MacdonaldFlow.Strip.horizontal_indicator`). These are the
coefficients of the horizontal Pieri rule P_σ g_d = ∑_ρ φ_{ρ/σ} P_ρ. It also proves that the
residual strip product, on shift vectors of total |λ| − |ν| − k, is ∑_σ ψ′_{σ/ν} times the
normalized indicator of σ, summed over the vertical strips σ/ν of size k
(`MacdonaldFlow.Strip.vertical_indicator`). These are the coefficients of the vertical Pieri rule
P_ν e_k = ∑_σ ψ′_{σ/ν} P_σ. `MacdonaldFlow.Strip.horizontal_word` and
`MacdonaldFlow.stripShiftIdentity` combine the two results along a word.

## Main results

* `MacdonaldFlow.Strip.horizontal_indicator`: D_d applied to the normalized indicator of σ.
* `MacdonaldFlow.Strip.vertical_indicator`: the residual strip product as a combination of
  normalized indicators.
* `MacdonaldFlow.Strip.shiftSum_expand`: an expansion of a shift sum for the suffix of a word gives an
  expansion for the whole word.

## Notation

The growing columns c_0 < ⋯ < c_{n−1} of λ/ν form the list c, and ρ′_j is the height of column
j of ρ. A shift vector a represents σ (`MacdonaldFlow.Strip.State`) if ν ⊆ σ ⊆ λ and
a_i + σ′_{c_i} = λ′_{c_i} for every i. D_c is the boundary factor of
`StanleyConj.MacdonaldFlowStripBoundary` (`MacdonaldFlow.Strip.boundary`). For a set I of letters,
a + 1_I is the vector that adds one to the entries of a in I (`MacdonaldFlow.advance`). The
difference operator of degree d at the source nodes acts on functions F of shift vectors by
(D_d F)(a) := Σ_I C_I(a) F(a + 1_I), summed over the d-element sets I of letters, where C_I(a) is
the shift coefficient (`MacdonaldFlow.shiftCoeff`). The shift sum along the one-entry list [d]
(`MacdonaldFlow.shiftSum`) applies D_d once. φ_{ρ/σ} and ψ′_{σ/ν} are the horizontal and vertical
Pieri coefficients of Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995),
VI (6.24)(i) and (iv), pp. 340–341 (`SymFun.hPieriCoeff`, `SymFun.vPieriCoeff`). The diagrams
obtained from σ by adding a horizontal strip of size d form the set `SymFun.hStrips σ d`, and the
diagrams obtained from ν by adding a vertical strip of size k form `SymFun.vStrips ν k`.

## Sources

The note `bdd_shifts.md`, §2, on the unpushed branch `codex/bdd-circular-lattice` (commit
`e8b6749`), compares the operators with the Pieri rules. The proof is outlined in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section "The strip shift and the
cone".
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

open Classical

variable {a : Fin (growingColumns ν lam) → ℕ}

/-- The normalized indicator of σ: the function of shift vectors a equal to D_c(σ)/D_c(ν) if a
represents σ and to zero otherwise, with c the growing columns of λ/ν. The factor
D_c(σ)/D_c(ν) cancels the boundary ratios of `MacdonaldFlow.Strip.Step.shiftCoeff_eq`, so the
difference operators act on these functions by the Pieri coefficients. -/
def indicator (ν lam σ : YoungDiagram) (a : Fin (growingColumns ν lam) → ℕ) : QQt :=
  if State ν lam a σ then boundary (column ν lam) σ / boundary (column ν lam) ν else 0

/-- Let ν ⊆ σ. For every shift vector a, the difference operator D_d applied to the normalized
indicator of σ has value at a equal to ∑_ρ φ_{ρ/σ} times the normalized indicator of ρ at a,
summed over the diagrams ρ such that ρ/σ is a horizontal strip of size d. A nonzero term on the
left comes from a horizontal step (`MacdonaldFlow.Strip.State.before`), and its coefficient is
φ_{ρ/σ} · D_c(ρ)/D_c(σ) by `MacdonaldFlow.Strip.State.shift`. The identity holds also at shift
vectors that represent no diagram. -/
theorem horizontal_indicator (hν : ν ≤ σ) (d : ℕ) (a : Fin (growingColumns ν lam) → ℕ) :
    shiftSum (Xnode ν lam) (indicator ν lam σ) [d] a =
      ∑ ρ ∈ hStrips σ d, hPieriCoeff σ ρ * indicator ν lam ρ a := by
  simp only [shiftSum]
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

/-- Let ν ⊆ λ and let a be a shift vector with ∑_i a_i + |ν| + k = |λ|. Then the residual
strip product at a is ∑_σ ψ′_{σ/ν} times the normalized indicator of σ at a, summed over the
diagrams σ such that σ/ν is a vertical strip of size k. At most one σ is represented by a
(`MacdonaldFlow.Strip.State.unique`). If one is, `MacdonaldFlow.Strip.State.stripProduct` evaluates
the product. If none is, the product is zero by `MacdonaldFlow.Strip.exists_vertical_state`. -/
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

/-- For a shift vector a and a set I of letters, the entries of a + 1_I (`MacdonaldFlow.advance`)
sum to ∑_i a_i + |I|. -/
theorem sum_advance (a : Fin n → ℕ) (I : Finset (Fin n)) :
    (∑ i, advance a I i) = (∑ i, a i) + I.card := by
  simp [advance, sum_add_distrib]

/-- Let w and v be lists of degrees. Suppose that for every shift vector l with
∑_i l_i = ∑_i a_i + ∑ w the shift sum of F for v at l equals ∑_{i ∈ S} b_i G_i(l). Then the
shift sum of F for the concatenation of w and v at a equals ∑_{i ∈ S} b_i times the shift sum of
G_i for w at a. Every path for w starting at a ends at a vector with this total. If an entry of w
exceeds n, both sides are zero. -/
theorem shiftSum_expand {α : Type*} (X : Fin n → QQt) (a : Fin n → ℕ)
    (w v : List ℕ) (F : (Fin n → ℕ) → QQt) (S : Finset α)
    (b : α → QQt) (G : α → (Fin n → ℕ) → QQt)
    (he : ∀ l : Fin n → ℕ, (∑ i, l i) = (∑ i, a i) + w.sum →
      shiftSum X F v l = ∑ i ∈ S, b i * G i l) :
    shiftSum X F (w ++ v) a = ∑ i ∈ S, b i * shiftSum X (G i) w a := by
  induction w generalizing a with
  | nil => simpa only [List.nil_append, shiftSum] using he a (by simp)
  | cons d w ih =>
    rw [List.cons_append, shiftSum]
    have h (I : Finset (Fin n)) (hi : I ∈ univ.powersetCard d) :=
      ih (advance a I) (fun l hl => he l (by
        rw [hl, sum_advance, (mem_powersetCard.mp hi).2, List.sum_cons, add_assoc]))
    calc
      _ = ∑ I ∈ univ.powersetCard d,
          shiftCoeff X a I * ∑ i ∈ S, b i * shiftSum X (G i) w (advance a I) :=
        sum_congr rfl fun I hi => by rw [h I hi]
      _ = _ := by
        simp only [mul_sum, shiftSum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun I _ => mul_left_comm _ _ _
end MacdonaldFlow.Strip
