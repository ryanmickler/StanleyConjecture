import StanleyConj.BddSmallMultiplicity
import StanleyConj.Hook21BddExterior
import StanleyConj.Hook21Schur
import StanleyConj.Hook21BddResidue

/-!
# Ben Dali–D'Adderio, Conjecture 3 for the input `(2,1^k)`

We prove nonnegativity outside the L-shaped triples and isolate the remaining
case in two ways. The direct formulation uses only the Macdonald Pieri rule.
The factorized formulation uses `macPair_hook21_eq_window` and leaves just
the sign of a normalized lattice polynomial. It uses a combined product for
the exterior and observers and thus does not require `MacLink`.
`Hook21BddTarget` proves the window sign and assembles the family theorem.
-/

open SymFun

namespace UnionCorr.Zeta

/-- For every monic Macdonald family and all `μ, λ, k`, the Macdonald coefficient with
`ν = (2,1^k)` belongs to `ℕ[α,γ]` after dividing each integral form by `1-t` per box.
Here `k` counts the parts equal to one. When sizes match, the total divisor
is `(1-t)^(2|λ|)`. The case `γ = 0` asks for Stanley's Jack nonnegativity.

H. Ben Dali and M. D'Adderio, *Macdonald characters from a new formula for
Macdonald polynomials*, [arXiv:2404.03904v2](https://arxiv.org/pdf/2404.03904v2#page=19),
(35)–(36) and Conjecture 3, pp. 18–19, restricted to this second input. -/
def bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_nu_eq_2_1k : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
    ∀ (μ lam : YoungDiagram) (k : ℕ), BddNonneg (bddPair macQ macT P μ (hook21 k) lam)

/-- For every hook input, triples outside the vertical strips with at least
three active columns satisfy Conjecture 3. Their Schur multiplicity is zero
or one by the Schur Pieri count. -/
theorem bddNonneg_hook21_of_not_lShaped {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {μ lam : YoungDiagram} {k : ℕ}
    (h : ¬ LShaped μ lam k) : BddNonneg (bddPair macQ macT P μ (hook21 k) lam) :=
  StanleySmooth.bddNonneg_of_lrCoeff_zero_or_one hP (Hook21.lrCoeff_hook21_of_not_lShaped h)

/-- The first hook `(2)` satisfies Conjecture 3 for arbitrary other input and output.
Two boxes can meet at most two columns. -/
theorem bddNonneg_hook21_zero {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (μ lam : YoungDiagram) :
    BddNonneg (bddPair macQ macT P μ (hook21 0) lam) := by
  apply bddNonneg_hook21_of_not_lShaped hP
  rintro ⟨hs, hsize, hc⟩
  have hle := Finset.card_image_le (s := lam.cells \ μ.cells) (f := Prod.snd)
  rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hs.1)] at hle
  unfold YoungDiagram.size at hsize
  unfold KTT.stripCols at hc
  omega

open Hook21Mac

/-- The remaining sign question expressed only in Pieri coefficients.
The factor `gPM` includes the subtraction of the column contribution. -/
def BddHook21Pieri : Prop :=
  ∀ (μ lam : YoungDiagram) (k : ℕ), LShaped μ lam k →
    BddNonneg (macC macQ macT μ * macC macQ macT (hook21 k) * macCU lam *
      gPM k μ lam / (1 - macT) ^ (2 * lam.size))

/-- On an L-shaped triple the BDD denominator is exactly `(1-t)^(2|λ|)`.
Macdonald VI (6.24)(iv) applied twice gives the numerator. -/
theorem bddPair_hook21_of_lShaped {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {μ lam : YoungDiagram} {k : ℕ}
    (h : LShaped μ lam k) :
    bddPair macQ macT P μ (hook21 k) lam =
      macC macQ macT μ * macC macQ macT (hook21 k) * macCU lam * gPM k μ lam /
        (1 - macT) ^ (2 * lam.size) := by
  have hs : μ.size + (hook21 k).size + lam.size = 2 * lam.size := by
    rw [Hook21.hook21_size_eq, ← h.2.1, two_mul]
  rw [bddPair_eq_macPair_div, macPair_hook21 hP, hs]

/-- Conjecture 3 for the hook family is equivalent to the explicit Pieri
inequality just on the L-shaped triples. The forward implication uses existence
of the Macdonald family, and the reverse implication treats all other triples
by the multiplicity-zero and multiplicity-one results. -/
theorem bdd_hook21_iff_pieri :
    bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_nu_eq_2_1k ↔ BddHook21Pieri := by
  constructor
  · intro h μ lam k hL
    obtain ⟨P, hP, _⟩ := macdonald1995_vi_eq_4_7_exists_unique
    rw [← bddPair_hook21_of_lShaped hP hL]
    exact h P hP μ lam k
  · intro h P hP μ lam k
    by_cases hL : LShaped μ lam k
    · rw [bddPair_hook21_of_lShaped hP hL]
      exact h μ lam k hL
    · exact bddNonneg_hook21_of_not_lShaped hP hL

/-- For a vertical strip in `n ≥ 3` columns, the normalized window
`PMacF/(1-t)^(n²+1)` has nonnegative integral coefficients in `α,γ` after
physical substitution. The exponent counts the labels outside a full
support. The exterior and observer hooks are normalized separately.
See `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §6, (10), in ordinary hook
signs here. `BddHook21Window_holds` in `Hook21BddTarget` proves this claim. -/
def BddHook21Window : Prop :=
  ∀ (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n),
    LShaped μ lam k →
    BddNonneg (PMacF n (zetaRowQ μ lam hn) (zetaColQ μ lam hn) (macT / macQ) /
      (1 - macT) ^ (n ^ 2 + 1))

/-- Assuming the Macdonald factorization and the normalized window sign,
Conjecture 3 holds for all hook inputs `(2,1^k)`. The exterior and observer
normalizations and the total count are proved in `Hook21BddExterior`. -/
theorem bdd_hook21_of_macLink_of_window (hlink : MacLink) (hw : BddHook21Window) :
    bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_nu_eq_2_1k := by
  intro P hP μ lam k
  by_cases hL : LShaped μ lam k
  · let n := (KTT.stripCols μ lam).card
    have hn : (KTT.stripCols μ lam).card = n := rfl
    rw [bddPair_eq_macPair_div, hlink P hP μ lam k n hn hL,
      ← exteriorObserverCount_add_window hn hL]
    exact BddNonneg.normalized_mul (bddNonneg_exterior_observers hn k) (hw μ lam k n hn hL)
  · exact bddNonneg_hook21_of_not_lShaped hP hL

/-- For every L-shaped triple, the direct Pieri factorization proves
Conjecture 3 as soon as the normalized lattice polynomial has nonnegative
coefficients. No smoothness theorem is used in this implication. -/
theorem bddNonneg_hook21_of_lShaped_of_window (hw : BddHook21Window)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {μ lam : YoungDiagram} {k : ℕ} (hL : LShaped μ lam k) :
    BddNonneg (bddPair macQ macT P μ (hook21 k) lam) := by
  let n := (KTT.stripCols μ lam).card
  have hn : (KTT.stripCols μ lam).card = n := rfl
  obtain ⟨d, hd, hp⟩ := outside_normalized hn hL.1 k
  rw [bddPair_eq_macPair_div, macPair_hook21_eq_window hn hP hL, ← hd]
  exact BddNonneg.normalized_mul hp (hw μ lam k n hn hL)

/-- Ben Dali–D'Adderio for all triples with input `(2,1^k)` follows from
the window sign alone. The direct Pieri calculation proves the physical
factorization and the geometric argument treats the other triples. -/
theorem bdd_hook21_of_window (hw : BddHook21Window) :
    bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_nu_eq_2_1k := by
  intro P hP μ lam k
  by_cases hL : LShaped μ lam k
  · exact bddNonneg_hook21_of_lShaped_of_window hw hP hL
  · exact bddNonneg_hook21_of_not_lShaped hP hL

/-- The same conclusion with the hook as the first input follows by
commutativity of multiplication of the two normalized forms. -/
theorem bddNonneg_hook21_first_of_window (hw : BddHook21Window)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (μ lam : YoungDiagram) (k : ℕ) :
    BddNonneg (bddPair macQ macT P (hook21 k) μ lam) := by
  rw [bddPair, mul_comm, ← bddPair]
  exact bdd_hook21_of_window hw P hP μ lam k

end UnionCorr.Zeta
