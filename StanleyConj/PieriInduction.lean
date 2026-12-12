import StanleyConj.MacVPieri
import StanleyConj.SchurPieri

/-!
# Induction by removing the last column

I. G. Macdonald, [*Symmetric Functions and Hall
Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), 2nd ed. (1995), proof
of VI (6.6)–(6.7), pp. 332–334, orders the terms in multiplication by `e_r` by degree and
dominance. We isolate the induction principle. Removing the last column gives a smaller
diagram, and adding it back in the first `r` rows gives the unique largest diagram among the
vertical strips.
-/

noncomputable section
open Finset YoungDiagram
namespace SymFun

/-- Summing over vertical strips of total size `n` amounts to choosing the rows
that grow in the first `n` rows. No partition of size `n` has more rows. -/
theorem sum_vStrips_by_rows {M : Type*} [AddCommMonoid M] (σ : YoungDiagram)
    (r n : ℕ) (hn : σ.size + r = n) (f : YoungDiagram → M) :
    ∑ lam ∈ vStrips σ r, f lam =
      ∑ I ∈ MacPieri.strips n r σ, f (PairForm.addStrip σ I) := by
  have hlen : σ.length ≤ n := σ.length_le_size.trans (by omega)
  have hfilter : (vStrips σ r).filter (fun lam => lam.length ≤ n) = vStrips σ r :=
    filter_true_of_mem fun lam hm =>
      lam.length_le_size.trans (((SchurFacts.mem_vStrips_iff _ _ _).mp hm).1.trans hn).le
  exact hfilter ▸ SchurFacts.sum_vStrips_eq' σ hlen r f

/-- To prove a property of every partition, remove its last column and recover
the original partition by adding one box in each of the first `r` rows. The
induction hypotheses cover the smaller partition and every other vertical
`r`-strip term of the same degree, which lies strictly below it in dominance. -/
theorem verticalPieri_induction (H : YoungDiagram → Prop) (hbot : H ⊥)
    (hstep : ∀ σ r n, 1 ≤ r → r ≤ n → σ.length ≤ n → σ.size + r = n → H σ →
      (∀ I ∈ (MacPieri.strips n r σ).erase (initSeg n r), H (PairForm.addStrip σ I)) →
      H (PairForm.addStrip σ (initSeg n r))) : ∀ μ, H μ := by
  classical
  suffices key : ∀ d k : ℕ, ∀ μ : YoungDiagram, μ.size = d →
      μ.domMeasure = k → H μ from fun μ => key _ _ μ rfl rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro μ hd hk
      by_cases hb : μ = ⊥
      · exact hb ▸ hbot
      obtain ⟨r, σ, hr, hrn, hσ, rfl⟩ := MacPieri.exists_decomp (hd ▸ μ.length_le_size) hb
      let I₀ := initSeg d r
      have hsz : σ.size + r = d := by
        rwa [MacPieri.size_addStrip hσ (MacPieri.anti_initSeg σ r), card_initSeg hrn] at hd
      apply hstep σ r d hr hrn hσ hsz (ihd _ (by omega) _ σ rfl rfl)
      intro I hI
      obtain ⟨hne, hm⟩ := mem_erase.mp hI
      have hdom := MacPieri.addStrip_domLE hrn hm
      have hne' : PairForm.addStrip σ I ≠ PairForm.addStrip σ I₀ := fun he =>
        hne (MacPieri.addStrip_inj (MacPieri.mem_strips.mp hm).2 (MacPieri.anti_initSeg σ r) he)
      exact ihk _ (hk ▸ domMeasure_lt hdom hne') _ (hdom.1.trans hd) rfl

end SymFun
