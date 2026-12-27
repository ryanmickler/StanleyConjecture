import StanleyConj.MacdonaldSchubertVertical

/-!
# Containment and a vertical predecessor for individual contributions

Our *Individual Schubert contributions for a hook input* (23 December
2026, unpublished), "Positions and support". Instead of removing
unchanged rows we use the general first-column expansion of
`MacdonaldFlow.input_expansion` and the ordered vertical strip rule.
This works without a hook assumption.
-/

noncomputable section
open Finset MvPolynomial YoungDiagram KnopInterp MacdonaldFlow
namespace SymFun.ColumnSplit.Schubert

variable {n : ℕ} {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- The only possible shape of a finite monic Macdonald polynomial is
its label, even for coordinates in other orders. -/
theorem Appears.monic (hp : IsMacdonaldP macQ macT P)
    (h : Appears lam (toPoly n (P μ))) : μ = lam := by
  by_contra he
  apply h.2
  by_cases hm : μ.length ≤ n
  · rw [orbitZero_iff]
    exact fun β hβ => (orderedCoordinate_spectrum β).symmetric_zero_of_orbit hp hβ h.1 hm he
  rw [macdonald1995_vi_eq_4_10_p_eq_zero_few_variables hp (not_le.mp hm)]
  exact OrbitZero.zero _

/-- Multiplying an arbitrary polynomial by a variable adds one cell to
some shape in its ordered support. -/
theorem Appears.variable {f : Alphabet n} {i : Fin n} (h : Appears lam (X i * f)) :
    ∃ ρ, Appears ρ f ∧ ρ ≤ lam := by
  have hr : Appears lam ((∏ k ∈ ({i} : Finset (Fin n)), X k) * f) := by simpa
  obtain ⟨ρ,hρ,hv⟩ := hr.squarefree
  exact ⟨ρ,hρ,((SchurFacts.mem_vStrips_iff _ _ _).mp hv).2.1⟩

/-- Any shape in a product contains a shape from the second factor.
Neither the product nor its factors need be symmetric. -/
theorem Appears.factor {f g : Alphabet n} (h : Appears lam (g*f)) :
    ∃ ρ, Appears ρ f ∧ ρ ≤ lam := by
  induction g using MvPolynomial.induction_on generalizing lam with
  | C c =>
    rw [← smul_eq_C_mul] at h
    exact ⟨_,h.of_smul,le_rfl⟩
  | add u v hu hv =>
    rw [add_mul] at h
    exact h.of_add.elim hu hv
  | mul_X u i ih =>
    rw [mul_comm u, mul_assoc] at h
    obtain ⟨σ,hσ,hs⟩ := h.variable
    obtain ⟨ρ,hρ,hr⟩ := ih hσ
    exact ⟨ρ,hρ,hr.trans hs⟩

/-- A product with the unshifted integral first input requires containment. -/
theorem Appears.contains (hp : IsMacdonaldP macQ macT P) {g : Alphabet n}
    (h : Appears lam (g * toPoly n (macJ macQ macT P μ))) : μ ≤ lam := by
  obtain ⟨ρ,hρ,hr⟩ := h.factor
  rw [macJ, map_smul] at hρ
  exact (hρ.of_smul.monic hp).le.trans hr

/-- A nonzero individual coefficient forces an appearing full-output
label for some prefix shift of the second input. -/
theorem exists_prefix_of_ne (hp : IsMacdonaldP macQ macT P) {S : Finset (Fin lam.length)}
    (hn : schubertCoefficient hp μ ν lam S ≠ 0) :
    ∃ k ≤ lam.length, Appears lam
      (shiftOp macQ (slots lam.length k) (toPoly lam.length (macJ macQ macT P ν)) *
        toPoly lam.length (macJ macQ macT P μ)) := by
  by_contra! hz
  exact hn (schubertCoefficient_zero_of_prefix_right hp
    (fun k hk => by_contra fun h => hz k hk ⟨le_rfl,h⟩) S)

/-- A nonzero individual contribution also requires a prefix test of
the first input, without using a reciprocity formula for fillings. -/
theorem exists_prefix_left_of_ne (hp : IsMacdonaldP macQ macT P) {S : Finset (Fin lam.length)}
    (hn : schubertCoefficient hp ν μ lam S ≠ 0) :
    ∃ k ≤ lam.length, Appears lam
      (shiftOp macQ (slots lam.length k) (toPoly lam.length (macJ macQ macT P ν)) *
        toPoly lam.length (macJ macQ macT P μ)) := by
  by_contra! hz
  exact hn (schubertCoefficient_zero_of_prefix hp
    (fun k hk => by_contra fun h => hz k hk ⟨le_rfl,h⟩) S)

/-- A shifted integral input of positive height requires a final
vertical strip of at least that height. -/
theorem Appears.vertical_predecessor (hp : IsMacdonaldP macQ macT P) (hν : 0 < ν.length)
    {k : ℕ} (hk : Appears lam
      (shiftOp macQ (slots n k) (toPoly n (macJ macQ macT P ν)) *
        toPoly n (macJ macQ macT P μ))) :
    ∃ ρ j, μ ≤ ρ ∧ lam ∈ vStrips ρ j ∧ ν.length ≤ j := by
  let c := (-1 : QQt)^ν.size
  have hc : c ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have h : Appears lam (shiftOp macQ (slots n k)
      (toPoly n (c • macJ macQ macT P ν)) * toPoly n (macJ macQ macT P μ)) := by
    rw [map_smul, map_smul, smul_mul_assoc]
    exact ⟨hk.1,fun hz => hk.2 ((orbitZero_smul_iff hc).mp hz)⟩
  unfold c at h
  rw [input_expansion hp hν, map_sum, map_sum, sum_mul] at h
  obtain ⟨κ,hκ,hw⟩ := h.of_sum
  rw [map_smul, map_smul, smul_mul_assoc] at hw
  have ht := hw.of_smul
  rw [mixedWord, map_mul, map_mul, mul_assoc] at ht
  obtain ⟨ρ,hρ,hv⟩ := ht.elementary
  have := (mem_words.mp hκ).1
  have := ν.length_le_size
  exact ⟨ρ,_,hρ.contains hp,hv,by omega⟩

/-- For a positive-height second input a nonzero individual contribution
forces a final vertical strip at least as large as that input's height. -/
theorem vertical_predecessor_of_ne (hp : IsMacdonaldP macQ macT P) (hν : 0 < ν.length)
    {S : Finset (Fin lam.length)} (hn : schubertCoefficient hp μ ν lam S ≠ 0) :
    ∃ ρ j, μ ≤ ρ ∧ lam ∈ vStrips ρ j ∧ ν.length ≤ j := by
  obtain ⟨_,_,hk⟩ := exists_prefix_of_ne hp hn
  exact hk.vertical_predecessor hp hν

/-- The homogeneous degree of a nonzero ordered coordinate determines
the output size. This applies to a prefix shift of either input. -/
theorem Appears.size_prefix (hp : IsMacdonaldP macQ macT P) {k : ℕ}
    (h : Appears lam (shiftOp macQ (slots n k) (toPoly n (macJ macQ macT P ν)) *
      toPoly n (macJ macQ macT P μ))) : μ.size + ν.size = lam.size := by
  rw [add_comm]
  by_contra hn
  apply h.2
  rw [orbitZero_iff]
  intro β hβ
  have hd := (isHomogeneous_shiftOp macQ (slots n k)
    (isHomogeneous_toPoly n (isHomogeneous_macJ hp ν))).mul
      (isHomogeneous_toPoly n (isHomogeneous_macJ hp μ))
  have he := (size_eq_of_inOrbit hβ).trans (size_ydFun h.1)
  rw [orderedCoordinate, LinearMap.comp_apply,
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hd),
    ite_eq_right (he ▸ Ne.symm hn : KnopInterp.size β ≠ ν.size + μ.size), map_zero]

end SymFun.ColumnSplit.Schubert

namespace SymFun.ColumnSplit
open Schubert

/-- Termwise noncontainment vanishing for arbitrary inputs, with no
size condition or comparison with fillings. -/
theorem schubertCoefficient_zero_of_not_le {P : YoungDiagram → SymFun QQt}
    (hp : IsMacdonaldP macQ macT P) {μ lam : YoungDiagram} (hm : ¬ μ ≤ lam)
    (ν : YoungDiagram) (S : Finset (Fin lam.length)) :
    schubertCoefficient hp μ ν lam S = 0 := by
  by_contra hn
  obtain ⟨_,_,h⟩ := exists_prefix_of_ne hp hn
  exact hm (h.contains hp)

end SymFun.ColumnSplit
