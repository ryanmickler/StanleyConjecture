import StanleyConj.HookRibbonInitialLine
import Mathlib.Algebra.Order.Rearrangement

/-!
# Comparison of the terms of a circular rank minor

Codex, `bdd_circular_chains.md` §2, Lemma 3 (52e4bc7). In a minor whose
diagonal lies on the selected line, the signed length excludes
permutations using the other line. The endpoint counts are then fixed.
The strict rearrangement inequality gives the unique winner.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset
open scoped MonomialOrder

variable {p k : ℕ}

/-- The product exponent of entries with source list `s` and target
list `r`. Permuting the target list gives the terms of the rank minor. -/
def entryExponent (pos t : Bool) (s r : Fin k → Fin p) : NCoord p →₀ ℕ :=
  ∑ i, Finsupp.single (lineEntry pos t (s i) (r i)) 1

/-- Every term of the minor has ordinary degree equal to its size. -/
theorem entryExponent_degree (pos t : Bool) (s r : Fin k → Fin p) :
    (entryExponent pos t s r).degree = k := by
  simp [entryExponent, map_sum, Finsupp.degree_single]

/-- The support is exactly the set of entries used, even if an entry
is repeated. -/
theorem entryExponent_support (pos t : Bool) (s r : Fin k → Fin p) :
    (entryExponent pos t s r).support =
      univ.image (fun i => lineEntry pos t (s i) (r i)) := by
  ext c
  rw [Finsupp.mem_support_iff, mem_image]
  constructor
  · intro h
    by_contra! hn
    apply h
    rw [entryExponent, Finsupp.finsetSum_apply]
    refine sum_eq_zero fun i hi => ?_
    exact Finsupp.single_eq_of_ne (hn i hi).symm
  · rintro ⟨i, hi, rfl⟩
    apply Nat.ne_of_gt
    change 1 ≤ (entryExponent pos t s r) (lineEntry pos t (s i) (r i))
    apply Finsupp.single_le_iff.mp
    exact single_le_sum (f := fun j => Finsupp.single (lineEntry pos t (s j) (r j)) 1)
      (fun _ _ => by exact bot_le) hi

/-- A term is supported on the prescribed line exactly when all its
entries satisfy the triangular test. -/
theorem entryExponent_onLine_iff (pos t : Bool) (s r : Fin k → Fin p) :
    OnLine pos (entryExponent pos t s r) ↔ ∀ i, (s i).val + t.toNat ≤ (r i).val := by
  rw [OnLine, entryExponent_support]
  simp only [forall_mem_image, mem_univ, forall_true_left, lineEntry_on_iff]

/-- Signed distance depends only on the two index lists as multisets. -/
theorem entryExponent_signedLength (pos t : Bool) (s r : Fin k → Fin p) (σ : Equiv.Perm (Fin k)) :
    signedLength pos (entryExponent pos t s (r ∘ σ)) =
      signedLength pos (entryExponent pos t s r) := by
  simp only [signedLength, entryExponent, map_sum, Finsupp.weight_single, one_smul,
    signedStep_entry, Function.comp_apply, sum_sub_distrib]
  rw [Equiv.sum_comp σ (fun i => 2 * ((r i).val : ℤ) + 1)]

/-- Endpoint counts are independent of the permutation as long as all
the selected entries are on the chosen line. -/
theorem entryExponent_endpointCount (pos t : Bool) (s r : Fin k → Fin p)
    (h : ∀ i, (s i).val + t.toNat ≤ (r i).val) (j : Fin p) :
    endpointCount j (entryExponent pos t s r) =
      (∑ i, if s i = j then 1 else 0) + ∑ i, if r i = j then 1 else 0 := by
  simp only [entryExponent, endpointCount, map_sum, Finsupp.weight_single, one_smul,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [endpointMultiplicity, lineArrow_entry pos t _ _ (h i)]

/-- The last cost before the tie order is a dot product in the
one-based indices on the chosen line. -/
theorem entryExponent_productScore (pos t : Bool) (s r : Fin k → Fin p)
    (h : ∀ i, (s i).val + t.toNat ≤ (r i).val) :
    productScore (entryExponent pos t s r) = ∑ i, ((s i).val + 1) * ((r i).val + 1) := by
  simp only [entryExponent, productScore, map_sum, Finsupp.weight_single, one_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [indexProduct, lineArrow_entry pos t _ _ (h i)]

/-- Strict rearrangement for two increasing lists. Equality would force
the permutation to be increasing and hence the identity. -/
theorem strict_rearrangement_fin {u v : Fin k → ℕ} (hu : StrictMono u) (hv : StrictMono v)
    (σ : Equiv.Perm (Fin k)) (hσ : σ ≠ 1) :
    ∑ i, u i * v (σ i) < ∑ i, u i * v i := by
  have hm : Monovary u v := fun _ _ hij => (hu (hv.lt_iff_lt.mp hij)).le
  apply hm.sum_mul_comp_perm_lt_sum_mul_iff.mpr
  intro he
  have hs : StrictMono σ := by
    intro i j hij
    apply lt_of_le_of_ne _ (σ.injective.ne hij.ne)
    by_contra! h
    exact (hu hij).not_ge (he (hv h))
  exact hσ (Equiv.ext fun i => congrFun hs.eq_id i)

/-- The identity term of a triangular rank minor strictly dominates
every other term of its full-matrix lift, on either line, for any
choice of the final tie order. -/
theorem entryExponent_perm_lt (m : MonomialOrder.{0,0} (NCoord p)) (pos t : Bool)
    {s r : Fin k → Fin p} (hs : StrictMono s) (hr : StrictMono r)
    (h : ∀ i, (s i).val + t.toNat ≤ (r i).val)
    (σ : Equiv.Perm (Fin k)) (hσ : σ ≠ 1) :
    entryExponent pos t s (r ∘ σ) ≺[chainOrderWith m] entryExponent pos t s r := by
  have hd := (entryExponent_degree pos t s (r ∘ σ)).trans (entryExponent_degree pos t s r).symm
  have he := entryExponent_signedLength pos t s r σ
  have hon := (entryExponent_onLine_iff pos t s r).mpr h
  by_cases hline : OnLine pos (entryExponent pos t s (r ∘ σ))
  · have h' := (entryExponent_onLine_iff pos t s (r ∘ σ)).mp hline
    rw [(signedLength_eq_iff pos _).mpr hline, (signedLength_eq_iff pos _).mpr hon] at he
    apply (chainOrderWith_lt_iff m _ _).mpr
    refine .inr ⟨hd, .inr ⟨by exact_mod_cast he, .inr ⟨?_, .inl ?_⟩⟩⟩
    · intro j
      rw [entryExponent_endpointCount pos t _ _ h', entryExponent_endpointCount pos t _ _ h]
      exact congrArg (_ + ·) (Equiv.sum_comp σ (fun i => if r i = j then (1 : ℕ) else 0))
    · rw [entryExponent_productScore pos t _ _ h', entryExponent_productScore pos t _ _ h]
      exact strict_rearrangement_fin (u := fun i => (s i).val + 1) (v := fun i => (r i).val + 1)
        (fun _ _ hij => Nat.succ_lt_succ (hs hij)) (fun _ _ hij => Nat.succ_lt_succ (hr hij)) σ hσ
  · exact precedes_of_offLine m hd he hline hon

end SymFun.HookRibbon.Circular
