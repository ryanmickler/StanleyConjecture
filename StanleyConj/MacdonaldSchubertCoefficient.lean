import StanleyConj.MacdonaldSchubertOrdered

/-!
# The individual Schubert coefficient

Our `bottom_positions.md` (17 December 2026, version `585b6fbf46c8`),
Theorem 2, first line of (6), and the length bounds of Theorem 3.
-/

noncomputable section
open Finset MvPolynomial MacCongruence
namespace SymFun.ColumnSplit

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- Disjoint lowering gives a polynomial on which the Hecke word acts. -/
theorem positionBlocks_regular (hp : IsMacdonaldP macQ macT P)
    (μ ν : YoungDiagram) (n j : ℕ) :
    ∃ D : Alphabet n, algebraMap _ (Localized n) D = positionBlocks P μ ν n j := by
  let J := (univ : Finset (Fin n)).filter (fun i => i.val < j)
  obtain ⟨f,hf⟩ := lower_block_regular hp (disjoint_compl_right (a := J))
    (macJ macQ macT P μ)
  obtain ⟨g,hg⟩ := lower_block_regular hp (disjoint_empty_left J) (macJ macQ macT P ν)
  rw [empty_shift] at hg
  exact ⟨f * g, by rw [map_mul, hf, hg]; rfl⟩

/-- The polynomial `D` in the first line of (6), before the Hecke shuffle. -/
def positionPolynomial (hp : IsMacdonaldP macQ macT P)
    (μ ν : YoungDiagram) (n j : ℕ) : Alphabet n :=
  (positionBlocks_regular hp μ ν n j).choose

/-- The representative realizes exactly the two lowered blocks. -/
theorem positionPolynomial_spec (hp : IsMacdonaldP macQ macT P)
    (μ ν : YoungDiagram) (n j : ℕ) :
    algebraMap _ (Localized n) (positionPolynomial hp μ ν n j) = positionBlocks P μ ν n j :=
  (positionBlocks_regular hp μ ν n j).choose_spec

/-- `G_{T,S}` by the ordered formula. Positions of the first input
are numbered from zero. The identification with the two-alphabet
filling formula is a written proof only. -/
def schubertCoefficient (hp : IsMacdonaldP macQ macT P) (μ ν lam : YoungDiagram)
    (S : Finset (Fin lam.length)) : QQt :=
  macT ^ (Sᶜ.card * S.card) * orderedFunctional hp lam
    (positionWord Sᶜ lam.length (positionPolynomial hp μ ν lam.length Sᶜ.card))

/-- No choice of functional or of polynomial representative changes the value. -/
theorem isSchubertCoefficient_iff (hp : IsMacdonaldP macQ macT P)
    {S : Finset (Fin lam.length)} {v : QQt} :
    IsSchubertCoefficient P μ ν lam S v ↔ v = schubertCoefficient hp μ ν lam S := by
  constructor
  · rintro ⟨L,hL,D,hD,rfl⟩
    have he := (existsUnique_ordered hp lam).unique hL (orderedFunctional_spec hp lam)
    have hd := IsFractionRing.injective (Alphabet lam.length) (Localized lam.length)
      (hD.trans (positionPolynomial_spec hp μ ν _ _).symm)
    rw [he, hd]
    rfl
  · rintro rfl
    exact ⟨_, orderedFunctional_spec hp lam, _, positionPolynomial_spec hp μ ν _ _, rfl⟩

/-- Existence and uniqueness hold for every monic family and every triple. -/
theorem existsUnique_schubertCoefficient (hp : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) (S : Finset (Fin lam.length)) :
    ∃! v, IsSchubertCoefficient P μ ν lam S v :=
  ⟨_, (isSchubertCoefficient_iff hp).mpr rfl, fun _ h => (isSchubertCoefficient_iff hp).mp h⟩

/-- The initial segment has the prescribed size whenever `j ≤ n`. -/
theorem prefix_card {j n : ℕ} (hj : j ≤ n) :
    ((univ : Finset (Fin n)).filter (fun i => i.val < j)).card = j := by
  exact card_bij' (fun i hi => (⟨i.val, (mem_filter.mp hi).2⟩ : Fin j))
    (fun i _ => (⟨i.val, i.isLt.trans_le hj⟩ : Fin n))
    (fun _ _ => mem_univ _) (fun i _ => mem_filter.mpr ⟨mem_univ _, i.isLt⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) |>.trans (by simp)

/-- The individual contribution vanishes unless both input diagrams
fit the alphabet and each has enough rows for its own positions. -/
theorem schubertCoefficient_eq_zero_of_notMem (hp : IsMacdonaldP macQ macT P)
    {S : Finset (Fin lam.length)} (h : Sᶜ.card ∉ indices μ ν lam) :
    schubertCoefficient hp μ ν lam S = 0 := by
  have hz : positionBlocks P μ ν lam.length Sᶜ.card = 0 := by
    let J := (univ : Finset (Fin lam.length)).filter (fun i => i.val < Sᶜ.card)
    have he : J.card = Sᶜ.card := prefix_card (by simpa using card_le_univ Sᶜ)
    by_cases hμ : μ.length ≤ lam.length
    · by_cases hν : ν.length ≤ lam.length
      · rw [indices, ite_eq_left (And.intro hμ hν), mem_Icc] at h
        unfold positionBlocks
        dsimp only
        by_cases hj : ν.length < J.card
        · have h0 := lower_block_zero hp (J := ∅) (disjoint_empty_left _) hj
          rw [empty_shift] at h0
          rw [h0, mul_zero]
        have hc : μ.length < Jᶜ.card := by
          rw [card_compl, Fintype.card_fin]
          omega
        rw [lower_block_zero hp disjoint_compl_right hc, zero_mul]
      simp [positionBlocks, lower, macJ,
        macdonald1995_vi_eq_4_10_p_eq_zero_few_variables hp (not_le.mp hν)]
    simp [positionBlocks, lower, macJ,
      macdonald1995_vi_eq_4_10_p_eq_zero_few_variables hp (not_le.mp hμ)]
  have hd := IsFractionRing.injective (Alphabet lam.length) (Localized lam.length)
    ((positionPolynomial_spec hp μ ν _ _).trans (hz.trans (map_zero _).symm))
  rw [schubertCoefficient, hd, map_zero, map_zero, mul_zero]

end SymFun.ColumnSplit
