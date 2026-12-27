import StanleyConj.HookRibbonDual
import StanleyConj.Hook21BddRibbon
import StanleyConj.Hook21BddTarget

/-!
# The mixed difference expansion for the L family

The **L family** consists of the triples with input `ν = (2, 1^k)`. For the triples of this family
with `λ/μ` a vertical strip in at least three columns, the Macdonald coefficient has an expansion

`G_T = Σ_{j=0}^{2N} (q-1)^j (t-1)^{2N-j} H_j(q,t)`, with `N = |λ|` and `H_j ∈ ℕ[q,t]`.

The expansion implies Ben Dali and D'Adderio's Conjecture 3 for the same triples
(`SymFun.HasMixedDifferenceExpansion.bddNonneg_div`). `Hook21MixedRibbon` proves it for the
whole family (`SymFun.HookRibbon.mixedDifference_L_family`).

The proof uses the balanced cone expansion of the proof of Conjecture 3
(`UnionCorr.Zeta.HookFan.ConeSum`). Each of its terms is a monomial in `q` and `t` with
nonnegative exponents times `n² + 1` binomials `1 - q^a t^b`. So each term has a hook expansion of
order `n² + 1` before the substitution `q = 1 + αγ`, `t = 1 + γ` is made.

* `UnionCorr.Zeta.HookFan.ConeSum.hookExpansion`: the expansion from a balanced cone sum.
* `SymFun.HookRibbon.activeExpansion_one`: the active factor of index one, for every physical
  choice of at least two pairs of nodes. No admitted results.
* `SymFun.HookRibbon.activeExpansion_of_min_le_one`: the active factor for `p = a + b + 1` ribbon
  components whenever `a ≤ 1` or `b ≤ 1`, by the symmetry of `HookRibbonDual`. This is not special
  to the L family. It is stated here because the case of index one uses the balanced cone sum.
  No admitted results.
* `UnionCorr.Zeta.mixedDifference_hook21_of_lShaped`: triples with `λ/μ` a vertical strip in at
  least three columns, where the Schur coefficient is at least two. No admitted results.
-/

open SymFun

noncomputable section

namespace UnionCorr.Zeta.HookFan

variable {ι : Type*}

/-- After the negative labels are reversed, the numerator of a term is a monomial in `q` and `t`
with natural exponents. This is the monomial of `corrected_lift`. -/
theorem corrected_isMono {z : ι → Label} {F : Finset ι} {u : ι → ℚ} {a b : ℤ}
    (hu : ∀ i ∈ F, u i ∈ Set.Icc (0 : ℚ) 1)
    (ha : (a : ℚ) = liftExponent z F u Label.a)
    (hb : (b : ℚ) = liftExponent z F u Label.b) :
    HookRibbon.IsMono
      ((macQ ^ a * macT ^ b) * ∏ i ∈ F, if (z i).negative then (z i).h else 1) := by
  have hq := corrected_nonneg hu _ ha
  have ht := corrected_nonneg hu _ hb
  refine ⟨(a + correction z F Label.a).toNat, (b + correction z F Label.b).toNat, ?_⟩
  rw [prod_correction, mul_mul_mul_comm, ← zpow_natCast macQ, ← zpow_natCast macT,
    ← zpow_add₀ macQ_ne_zero, ← zpow_add₀ macT_ne_zero, ← zpow_natCast macQ,
    ← zpow_natCast macT, Int.toNat_of_nonneg hq, Int.toNat_of_nonneg ht]

variable [Fintype ι] [DecidableEq ι]

/-- One cone term is a monomial with natural exponents times one binomial `1 - q^a t^b` for each
label outside its support. So it has a hook expansion whose order is the number of these labels.
The `m` reversed labels of the support cancel the sign `(-1)^m`. -/
theorem cone_term_hookExpansion {z : ι → Label} {F : Finset ι} {u : ι → ℚ} {a b : ℤ} {m : ℕ}
    (hbal : (F.filter fun i => (z i).negative).card = m)
    (hu : ∀ i ∈ F, u i ∈ Set.Icc (0 : ℚ) 1)
    (ha : (a : ℚ) = liftExponent z F u Label.a)
    (hb : (b : ℚ) = liftExponent z F u Label.b) :
    HasHookExpansion (Finset.univ \ F).card ((-1 : QQt) ^ m * (∏ i : ι, (1 - (z i).h)) *
      (macQ ^ a * macT ^ b / ∏ i ∈ F, (1 - (z i).character))) := by
  have hF : (∏ i ∈ F, (1 - (z i).h)) =
      (-1 : QQt) ^ m * (∏ i ∈ F, if (z i).negative then (z i).h else 1) *
        ∏ i ∈ F, (1 - (z i).character) := by
    simp_rw [Label.reverse]
    rw [Finset.prod_mul_distrib, Link.prod_ite_neg_left, hbal]
  by_cases hd : (∏ i ∈ F, (1 - (z i).character)) = 0
  · simpa only [hd, div_zero, mul_zero] using HasHookExpansion.zero _
  have hs : (-1 : QQt) ^ m * (-1) ^ m = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [← Finset.prod_sdiff (Finset.subset_univ F) (f := fun i => 1 - (z i).h), hF]
  have hp := (HasHookExpansion.of_isMono (corrected_isMono hu ha hb)).mul
    (HasHookExpansion.prod (Finset.univ \ F) (f := fun i => 1 - (z i).h)
      fun i _ => .one_sub_of_isMono ⟨(z i).a, (z i).b, rfl⟩)
  rw [zero_add] at hp
  convert hp using 1
  rw [← mul_div_assoc, div_eq_iff hd]
  linear_combination (macQ ^ a * macT ^ b * (∏ i ∈ F, if (z i).negative then (z i).h else 1) *
    (∏ i ∈ Finset.univ \ F, (1 - (z i).h)) * (∏ i ∈ F, (1 - (z i).character))) * hs

/-- **A balanced cone sum has a hook expansion** of order `(m+1)² + 1`. This is the statement of
`ConeSum.nonneg` before division by `(1-t)^{(m+1)²+1}`. -/
theorem ConeSum.hookExpansion {m : ℕ} {z : ι → Label} {H : QQt} (E : ConeSum m z H)
    (hcount : Fintype.card ι = (m + 1) ^ 2 + 1 + 2 * m) :
    HasHookExpansion ((m + 1) ^ 2 + 1) ((-1 : QQt) ^ m * (∏ i : ι, (1 - (z i).h)) * H) := by
  let _ := E.terms
  rw [E.identity, Finset.mul_sum]
  refine HasHookExpansion.sum _ fun j _ => ?_
  have h := cone_term_hookExpansion (E.balance j) (E.bounds j) (E.liftQ j) (E.liftT j)
  rwa [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    hcount, E.full, Nat.add_sub_cancel] at h

end UnionCorr.Zeta.HookFan

namespace SymFun.HookRibbon

open UnionCorr.Zeta.HookFan in
/-- **The active factor of index one has a hook expansion** of order `p² + 1` at every physical
choice of `p ≥ 2` pairs of nodes. -/
theorem activeExpansion_one (p : ℕ) (hp : 2 ≤ p) : ActiveExpansion p 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  intro X Y h
  obtain ⟨z, hz, ⟨E⟩⟩ := Path.windowExpansion h
  rw [Path.activeFactor_series h hz]
  exact E.hookExpansion (card_index (m + 1))

/-- **The expansion of the active factor when one of the two ranks is at most one.** For
`a + b + 1 = p` with `a ≤ 1` or `b ≤ 1`, the active factor has a hook expansion of order
`p² + 1` at all physical nodes. This covers all ranks for at most four ribbon components. For
`a, b ≥ 2` this expansion at all physical nodes is not proved in Lean. The proof of the mixed
difference expansion of the Macdonald coefficient for every hook input
(`hook_mixedDifference_holds` in `HookRibbonPhysical`) does not use it. -/
theorem activeExpansion_of_min_le_one {p a b : ℕ} (hab : a + b + 1 = p) (h : min a b ≤ 1) :
    ActiveExpansion p a := by
  have key : ∀ {c d : ℕ}, c + d + 1 = p → c ≤ 1 → ActiveExpansion p c := by
    intro c d hcd hc
    interval_cases c
    · exact activeExpansion_zero p
    · exact activeExpansion_one p (by omega)
  rcases le_total a b with hle | hle
  · exact key hab (by omega)
  · exact (key (c := b) (d := a) (by omega) (by omega)).dual hab

/-- For at most four components every rank `a < p` is covered. -/
theorem activeExpansion_of_le_four {p a : ℕ} (hp : p ≤ 4) (ha : a < p) : ActiveExpansion p a :=
  activeExpansion_of_min_le_one (b := p - 1 - a) (by omega) (by omega)

end SymFun.HookRibbon

namespace UnionCorr.Hook21Mac

open Classical Zeta

variable {μ lam : YoungDiagram} {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)

/-- The product outside the square has a hook expansion of order `d`, where `d + n² + 1` is the
total number of boxes of the triple. It is a product of `d` binomials `1 - q^u t^v`. -/
theorem outside_hookExpansion (hs : KTT.IsVerticalStrip μ lam) (k : ℕ) :
    ∃ d : ℕ, d + (n ^ 2 + 1) = μ.size + (hook21 k).size + lam.size ∧
      HasHookExpansion d (outsideProduct hn k) := by
  let S := μ.cells.disjSum lam.cells \ Finset.univ.image (squareCell hn)
  have hsub : Finset.univ.image (squareCell hn) ⊆ μ.cells.disjSum lam.cells :=
    Finset.image_subset_iff.mpr fun p _ => squareCell_mem hn hs p
  refine ⟨S.card + 1 + k, ?_, ?_⟩
  · have hcard : S.card + n ^ 2 = μ.cells.card + lam.cells.card := by
      have h := Nat.sub_add_cancel (Finset.card_le_card hsub)
      rw [← Finset.card_sdiff_of_subset hsub] at h
      change S.card + _ = _ at h
      rw [Finset.card_image_of_injective _ (squareCell_injective hn hs), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Finset.card_disjSum, ← pow_two] at h
      exact h
    rw [Hook21.hook21_size_eq]
    unfold YoungDiagram.size
    omega
  · unfold outsideProduct
    refine (HasHookExpansion.mul ?_ (.one_sub_of_isMono .q)).mul ?_
    · refine HasHookExpansion.prod _ ?_
      rintro (c | c) _ <;> simp only [stripHook] <;> split <;>
        exact .one_sub_of_isMono ⟨_, _, rfl⟩
    · unfold hookTail
      simpa only [Finset.card_range] using HasHookExpansion.prod (Finset.range k)
        (f := fun i => 1 - macT ^ (i + 1)) fun i _ =>
          .one_sub_of_isMono ⟨0, i + 1, by rw [pow_zero, one_mul]⟩

end UnionCorr.Hook21Mac

namespace UnionCorr.Zeta

open Hook21Mac

/-- **The mixed difference expansion at Schur coefficient at least two in the L family.** If
`λ/μ` is a vertical strip of `k + 2` boxes in at least three columns, the Macdonald coefficient of
`(μ, (2,1^k); λ)` has a mixed difference expansion of order `2|λ|` with coefficients in `ℕ`. The
proof uses no admitted results. -/
theorem mixedDifference_hook21_of_lShaped {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {μ lam : YoungDiagram} {k : ℕ} (hL : LShaped μ lam k) :
    HasMixedDifferenceExpansion ℕ (2 * lam.size) (macPair macQ macT P μ (hook21 k) lam) := by
  obtain ⟨m, hn⟩ : ∃ m, (KTT.stripCols μ lam).card = m + 1 :=
    Nat.exists_eq_add_of_le' (by have := hL.2.2; omega)
  obtain ⟨d, hd, hx⟩ := outside_hookExpansion hn hL.1 k
  obtain ⟨E⟩ := HookFan.WindowExpansion_holds μ lam k m hn hL
  have hw := hx.mul (E.hookExpansion (HookFan.card_index m))
  rw [← HookFan.PMacF_eq_pathSeries hn hL, ← macPair_hook21_eq_window hn hP hL, hd,
    Hook21.hook21_size_eq, ← hL.2.1, ← two_mul] at hw
  exact hw.mixed

end UnionCorr.Zeta
