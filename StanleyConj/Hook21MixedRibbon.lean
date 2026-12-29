import StanleyConj.HookRibbonSum
import StanleyConj.Hook21Mixed

/-!
# The mixed difference expansion for hook inputs with a small active rank

For the triples `((r+1, 1^l), ν; λ)` with a hook input we prove the mixed difference expansion of
the Macdonald coefficient and Ben Dali and D'Adderio's Conjecture 3 when `λ/ν` meets at most
`l + 2` rows or at most `r + 2` columns. No admitted results are used, and there is no condition on the
Littlewood–Richardson coefficient. This includes

* every `ν, λ` when `λ/ν` has at most four components
  (`mixedDifference_hook_of_card_components_le_four`);
* every `ν, λ` when `r ≤ 1` or `l ≤ 1` (`mixedDifference_hook_of_arm_or_leg_le_one`), in
  particular the whole L family `(2, 1^k)` (`mixedDifference_L_family`, `bdd_L_family`), where the
  earlier proof uses the three cited inputs of Conjecture 8.5 at Littlewood–Richardson coefficient
  one.

The number of components minus one is `a + b`, where `a + l + 1` is the number of rows and
`b + r + 1` the number of columns met by `λ/ν`. For `a ≤ 1` or `b ≤ 1` the expansion of the active
factor is `HookRibbon.activeExpansion_of_min_le_one`. For `a, b ≥ 2` it is stated as
`ActiveExpansionGeTwo` and is not proved in Lean. The theorems `hook_mixedDifference_of_geTwo` and
`bdd_hook_inputs_of_geTwo` deduce both results for every hook input from this statement.

`HookRibbonPhysical` proves both results for every hook input by another argument, from the
geometry of the union tangent cone. That argument does not use `ActiveExpansionGeTwo`, but it
depends on three admitted published results.

Stanley's Conjecture 8.3 follows for the same triples
(`stanley_8_3_hook_of_arm_or_leg_le_one`, `stanley_8_3_hook_of_rows_or_cols`).

The form of the expansion is due to GPT Astra 6.3, building on the work of this collaboration.
-/

open MvPolynomial

noncomputable section

namespace SymFun.HookRibbon

variable {P : YoungDiagram → SymFun QQt}

/-- **The mixed difference expansion for hook inputs with a small active rank.** If `λ/ν` meets at
most `l + 2` rows or at most `r + 2` columns, then the Macdonald coefficient of
`((r+1, 1^l), ν; λ)` has a mixed difference expansion of order `2|λ|` with coefficients in `ℕ`. -/
theorem mixedDifference_hook_of_rows_or_cols (hP : IsMacdonaldP macQ macT P) {r l : ℕ}
    {ν lam : YoungDiagram}
    (h : (actRows ν lam).card ≤ l + 2 ∨ (actCols ν lam).card ≤ r + 2) :
    HasMixedDifferenceExpansion ℕ (2 * lam.size) (macPair macQ macT P (hookShape r l) ν lam) :=
  mixedDifference_of_activeExpansion hP r l ν lam fun a b hab ha hb =>
    activeExpansion_of_min_le_one hab (by omega)

/-- **Ben Dali–D'Adderio's Conjecture 3 for hook inputs with a small active rank.** If `λ/ν` meets
at most `l + 2` rows or at most `r + 2` columns, then the normalized coefficient of
`((r+1, 1^l), ν; λ)` is a polynomial in `α` and `γ` with nonnegative integer coefficients. -/
theorem bdd_hook_of_rows_or_cols (hP : IsMacdonaldP macQ macT P) {r l : ℕ} {ν lam : YoungDiagram}
    (h : (actRows ν lam).card ≤ l + 2 ∨ (actCols ν lam).card ≤ r + 2) :
    BddNonneg (bddPair macQ macT P (hookShape r l) ν lam) :=
  bddNonneg_of_mixedDifference hP (mixedDifference_hook_of_rows_or_cols hP h)

/-- **The mixed difference expansion for hook inputs with at most four components.** If `λ/ν` has
at most four components, then the Macdonald coefficient of `((r+1, 1^l), ν; λ)` has a mixed
difference expansion of order `2|λ|` with coefficients in `ℕ`. The set `tops ν λ` consists of the
rows of the first cells of the components when `λ/ν` contains no square of four cells. When it
contains such a square, the coefficient is zero. -/
theorem mixedDifference_hook_of_card_components_le_four (hP : IsMacdonaldP macQ macT P)
    (r l : ℕ) {ν lam : YoungDiagram} (h : (tops ν lam).card ≤ 4) :
    HasMixedDifferenceExpansion ℕ (2 * lam.size) (macPair macQ macT P (hookShape r l) ν lam) :=
  mixedDifference_of_activeExpansion hP r l ν lam fun _ _ _ _ _ =>
    activeExpansion_of_le_four h (by omega)

/-- **Ben Dali–D'Adderio's Conjecture 3 for hook inputs with at most four components.** -/
theorem bdd_hook_of_card_components_le_four (hP : IsMacdonaldP macQ macT P) (r l : ℕ)
    {ν lam : YoungDiagram} (h : (tops ν lam).card ≤ 4) :
    BddNonneg (bddPair macQ macT P (hookShape r l) ν lam) :=
  bddNonneg_of_mixedDifference hP (mixedDifference_hook_of_card_components_le_four hP r l h)

/-! ### Hooks with arm or leg at most one -/

/-- **The mixed difference expansion for hooks with arm or leg at most one.** Let `r ≤ 1` or
`l ≤ 1`. For all `ν, λ` the Macdonald coefficient of `((r+1, 1^l), ν; λ)` has a mixed difference
expansion of order `2|λ|` with coefficients in `ℕ`. No admitted results are used, also when the
Littlewood–Richardson coefficient is one. The number of components is at most the number of rows
and at most the number of columns met by `λ/ν`. So the active ranks satisfy `a ≤ r` and `b ≤ l`. -/
theorem mixedDifference_hook_of_arm_or_leg_le_one (hP : IsMacdonaldP macQ macT P) {r l : ℕ}
    (h : r ≤ 1 ∨ l ≤ 1) (ν lam : YoungDiagram) :
    HasMixedDifferenceExpansion ℕ (2 * lam.size) (macPair macQ macT P (hookShape r l) ν lam) :=
  mixedDifference_of_activeExpansion hP r l ν lam fun a b hab ha hb => by
    have h1 : (tops ν lam).card ≤ (actRows ν lam).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (tops ν lam).card ≤ (actCols ν lam).card := by
      rw [actCols_eq, Finset.card_union_of_disjoint disjoint_link_first, firstCols,
        Finset.card_image_of_injOn first_inj]
      exact Nat.le_add_left _ _
    exact activeExpansion_of_min_le_one hab (by omega)

/-- **Ben Dali–D'Adderio's Conjecture 3 for hooks with arm or leg at most one**, for every other
input and every output, without admitted results. -/
theorem bdd_hook_of_arm_or_leg_le_one (hP : IsMacdonaldP macQ macT P) {r l : ℕ}
    (h : r ≤ 1 ∨ l ≤ 1) (ν lam : YoungDiagram) :
    BddNonneg (bddPair macQ macT P (hookShape r l) ν lam) :=
  bddNonneg_of_mixedDifference hP (mixedDifference_hook_of_arm_or_leg_le_one hP h ν lam)

/-- The shape `(2, 1^k)` is the hook with arm one and leg `k`. -/
theorem hook21_eq_hookShape (k : ℕ) : UnionCorr.hook21 k = hookShape 1 k := rfl

/-- **The mixed difference expansion for the L family, without admitted results.** For all
`μ, λ, k` the Macdonald coefficient of `(μ, (2,1^k); λ)` has a mixed difference expansion of order
`2|λ|` with coefficients in `ℕ`. The triples with Littlewood–Richardson coefficient one are
included, and the proof does not use the cited inputs of Conjecture 8.5. -/
theorem mixedDifference_L_family (hP : IsMacdonaldP macQ macT P) (μ lam : YoungDiagram) (k : ℕ) :
    HasMixedDifferenceExpansion ℕ (2 * lam.size)
      (macPair macQ macT P μ (UnionCorr.hook21 k) lam) := by
  have h : macPair macQ macT P μ (UnionCorr.hook21 k) lam =
      macPair macQ macT P (hookShape 1 k) μ lam :=
    congrArg (fun x => macForm macQ macT x (macJ macQ macT P lam)) (mul_comm _ _)
  rw [h]
  exact mixedDifference_hook_of_arm_or_leg_le_one hP (Or.inl le_rfl) μ lam

/-- **Ben Dali–D'Adderio's Conjecture 3 for the L family, without admitted results.** This is the
statement of `UnionCorr.Zeta.bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_nu_eq_2_1k_holds`
with a proof that does not use the cited inputs of Conjecture 8.5. -/
theorem bdd_L_family (hP : IsMacdonaldP macQ macT P) (μ lam : YoungDiagram) (k : ℕ) :
    BddNonneg (bddPair macQ macT P μ (UnionCorr.hook21 k) lam) := by
  rw [hook21_eq_hookShape, bddPair, mul_comm, ← bddPair]
  exact bdd_hook_of_arm_or_leg_le_one hP (Or.inl le_rfl) μ lam

/-! ### Stanley's Conjecture 8.3 -/

/-- Stanley's nonnegativity for one triple with a hook input, from the normalized Macdonald
coefficients. When the sizes do not match the Jack pairing is zero. -/
private theorem jack_of_bdd {P : YoungDiagram → SymFun (RatFunc ℚ)} (hP : IsJackP jackAlpha P)
    {r l : ℕ} {ν lam : YoungDiagram}
    (h : ∀ Q : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT Q →
      BddNonneg (bddPair macQ macT Q (hookShape r l) ν lam)) :
    ∃ f : Polynomial ℕ, Polynomial.aeval jackAlpha f =
      jackPair jackAlpha P (hookShape r l) ν lam := by
  obtain ⟨Q, hQ, _⟩ := macdonald1995_vi_eq_4_7_exists_unique
  by_cases hs : (hookShape r l).size + ν.size = lam.size
  · exact jack_nonneg_of_bdd hQ hP hs (h Q hQ)
  · have hJ (ρ : YoungDiagram) : IsHomogeneous (jackJ jackAlpha P ρ) ρ.size :=
      isHomogeneous_smul (IsOrthoTriangular.homogeneous hP ρ) _
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact (diagForm_eq_zero_of_isHomogeneous _ (IsWeightedHomogeneous.mul (hJ _) (hJ ν))
      (hJ lam) hs).symm

/-- **Stanley's Conjecture 8.3 for hooks with arm or leg at most one.** Let `r ≤ 1` or `l ≤ 1`.
For all `ν, λ` the integral Jack pairing of `((r+1, 1^l), ν; λ)` is a polynomial in `α` with
coefficients in `ℕ`. No admitted results are used. For `r = 1` this is the L family. -/
theorem stanley_8_3_hook_of_arm_or_leg_le_one {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) {r l : ℕ} (h : r ≤ 1 ∨ l ≤ 1) (ν lam : YoungDiagram) :
    ∃ f : Polynomial ℕ, Polynomial.aeval jackAlpha f =
      jackPair jackAlpha P (hookShape r l) ν lam :=
  jack_of_bdd hP fun _ hQ => bdd_hook_of_arm_or_leg_le_one hQ h ν lam

/-- **Stanley's Conjecture 8.3 for hook inputs with a small active rank.** If `λ/ν` meets at most
`l + 2` rows or at most `r + 2` columns, then the integral Jack pairing of `((r+1, 1^l), ν; λ)` is
a polynomial in `α` with coefficients in `ℕ`. No admitted results are used. -/
theorem stanley_8_3_hook_of_rows_or_cols {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) {r l : ℕ} {ν lam : YoungDiagram}
    (h : (actRows ν lam).card ≤ l + 2 ∨ (actCols ν lam).card ≤ r + 2) :
    ∃ f : Polynomial ℕ, Polynomial.aeval jackAlpha f =
      jackPair jackAlpha P (hookShape r l) ν lam :=
  jack_of_bdd hP fun _ hQ => bdd_hook_of_rows_or_cols hQ h

/-! ### The active factor when both ranks are at least two -/

/-- **The expansion of the active factor when both ranks are at least two.** For `2 ≤ a ≤ b` the
active factor with `p = a + b + 1` components has a hook expansion of order `p² + 1` at all
physical nodes. The first case is `p = 5`, `a = b = 2`. This statement is not proved in Lean. The
conjectures for every hook input do not depend on it (`HookRibbonPhysical`).

GPT Astra 6.3 gives a written proof, unpublished: Theorem 8 of `mixed_hook_tours.md` (15 December
2026, `6a9e64d`). It uses a shelling of a squarefree degeneration of the variety of circular
complexes. The theorem `Circular.universalActiveExpansion_of_circular` reduces the statement to two
inputs. Lean proves the first, the shelling, in all ranks (`Circular.circularShelling_holds`). The
second, the face identity `Circular.CircularFaceIdentity`, is not proved in Lean. -/
def ActiveExpansionGeTwo : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a ≤ b → ActiveExpansion (a + b + 1) a

/-- `ActiveExpansionGeTwo` gives the expansion of the active factor for every rank. The ranks at
most one are proved above, and the symmetry exchanges `a` and `b`. -/
theorem ActiveExpansionGeTwo.all (h : ActiveExpansionGeTwo) {p a : ℕ} (hap : a < p) :
    ActiveExpansion p a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hap
  by_cases h1 : min a b ≤ 1
  · exact activeExpansion_of_min_le_one rfl h1
  · rcases le_total a b with hab | hab
    · exact h a b (by omega) hab
    · refine ActiveExpansion.dual (b := b) rfl ?_
      have h2 := h b a (by omega) hab
      rwa [add_comm b a] at h2

/-- **The mixed difference expansion for all hook inputs from `ActiveExpansionGeTwo`.** The theorem
`hook_mixedDifference_holds` in `HookRibbonPhysical` proves the conclusion without this
hypothesis. -/
theorem hook_mixedDifference_of_geTwo (h : ActiveExpansionGeTwo) : HookMixedDifference :=
  hook_mixedDifference_of_active fun _ _ hap => h.all hap

/-- **Ben Dali–D'Adderio's Conjecture 3 for all hook inputs from `ActiveExpansionGeTwo`.** The
theorem `bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_hook_inputs_holds` in
`HookRibbonPhysical` proves the conclusion without this hypothesis. -/
theorem bdd_hook_inputs_of_geTwo (h : ActiveExpansionGeTwo) :
    bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_hook_inputs :=
  bdd_hook_inputs_of_mixedDifference (hook_mixedDifference_of_geTwo h)

end SymFun.HookRibbon
