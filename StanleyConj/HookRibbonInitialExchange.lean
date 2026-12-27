import StanleyConj.HookRibbonInitialContraction

/-!
# Comparing terms in a contraction

Codex, `bdd_circular_chains.md`, §2, Lemma 3, commit 52e4bc7. The middle
index is replaced in both minors, keeping the slots fixed. Every product
of permutation terms with the new index larger loses to the original
diagonal by signed length or by the endpoint comparison.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial
open scoped MonomialOrder

variable {p k l : ℕ}

set_option maxHeartbeats 800000 in
/-- Every nonzero minor leads with some permutation of its targets.
This also works when the diagonal is not on the chosen line. -/
theorem degree_rankMinor_perm (m : MonomialOrder.{0,0} (NCoord p)) (pos t : Bool)
    (s r : Fin k → Fin p) (h : rankMinor pos t s r ≠ 0) :
    ∃ σ : Equiv.Perm (Fin k), m.degree (rankMinor pos t s r) =
      entryExponent pos t s (r ∘ σ) := by
  have he : rankMinor pos t s r = ∑ σ : Equiv.Perm (Fin k),
      monomial (entryExponent pos t s (r ∘ σ)) ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    rw [rankMinor, Matrix.det_apply']
    refine sum_congr rfl fun σ _ => ?_
    rw [entryExponent, monomial_sum_index, map_intCast]
    simp only [Matrix.of_apply, Function.comp_apply, MvPolynomial.X]
  have hm : m.degree (rankMinor pos t s r) ∈ (rankMinor pos t s r).support :=
    m.degree_mem_support h
  generalize m.degree (rankMinor pos t s r) = d at hm ⊢
  rw [he] at hm
  obtain ⟨σ, _, hσ⟩ := mem_biUnion.mp (MvPolynomial.support_sum hm)
  exact ⟨σ, mem_singleton.mp (MvPolynomial.support_monomial_subset hσ)⟩

/-- Replacing one index in a sum changes only its corresponding term. -/
theorem sum_replace_add {R : Type*} [AddCommMonoid R] (w : Fin p → R) (s : Fin k → Fin p)
    (i : Fin k) (q : Fin p) :
    (∑ z, w (Function.update s i q z)) + w (s i) = (∑ z, w (s z)) + w q := by
  have he : (∑ z ∈ univ.erase i, w (Function.update s i q z)) =
      ∑ z ∈ univ.erase i, w (s z) := by
    refine sum_congr rfl fun z hz => ?_
    rw [Function.update_of_ne (mem_erase.mp hz).1]
  rw [← add_sum_erase _ (fun z => w (Function.update s i q z)) (mem_univ i),
    ← add_sum_erase _ (fun z => w (s z)) (mem_univ i), he, Function.update_self]
  ac_rfl

/-- The two signed contributions of the common middle index cancel. -/
theorem signedLength_exchange (pos t : Bool) (s r : Fin k → Fin p) (u v : Fin l → Fin p)
    (i : Fin k) (j : Fin l) (he : s i = v j) (q : Fin p)
    (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)) :
    signedLength pos (entryExponent pos t (Function.update s i q) (r ∘ σ) +
        entryExponent pos (!t) u ((Function.update v j q) ∘ τ)) =
      signedLength pos (entryExponent pos t s r + entryExponent pos (!t) u v) := by
  rw [map_add, map_add, entryExponent_signedLength, entryExponent_signedLength]
  have hs := sum_replace_add (fun z => 2 * (z.val : ℤ) + 2 * t.toNat) s i q
  have hv := sum_replace_add (fun z => 2 * (z.val : ℤ) + 1) v j q
  rw [he] at hs
  simp only [signedLength, entryExponent, map_sum, Finsupp.weight_single, one_smul,
    signedStep_entry, sum_sub_distrib]
  omega

/-- Both factors must be on the line for their product to be on it. -/
theorem onLine_add (pos : Bool) (d e : NCoord p →₀ ℕ) :
    OnLine pos (d + e) ↔ OnLine pos d ∧ OnLine pos e := by
  simp only [OnLine, Finsupp.support_add_eq_union, Finset.forall_mem_union]

/-- A simultaneous replacement of the common middle index contributes
two new counts at `q` and removes two at the old index. -/
theorem endpointCount_exchange (pos t : Bool) (s r : Fin k → Fin p) (u v : Fin l → Fin p)
    (i : Fin k) (j : Fin l) (he : s i = v j) (q : Fin p)
    (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l))
    (h : OnLine pos (entryExponent pos t s r + entryExponent pos (!t) u v))
    (h' : OnLine pos (entryExponent pos t (Function.update s i q) (r ∘ σ) +
        entryExponent pos (!t) u ((Function.update v j q) ∘ τ))) (z : Fin p) :
    endpointCount z (entryExponent pos t (Function.update s i q) (r ∘ σ) +
        entryExponent pos (!t) u ((Function.update v j q) ∘ τ)) + (if s i = z then 2 else 0) =
      endpointCount z (entryExponent pos t s r + entryExponent pos (!t) u v) +
        (if q = z then 2 else 0) := by
  simp only [onLine_add, entryExponent_onLine_iff] at h h'
  rw [map_add, map_add, entryExponent_endpointCount _ _ _ _ h'.1,
    entryExponent_endpointCount _ _ _ _ h'.2, entryExponent_endpointCount _ _ _ _ h.1,
    entryExponent_endpointCount _ _ _ _ h.2]
  let w := fun x : Fin p => if x = z then 1 else 0
  have hs := sum_replace_add w s i q
  have hv := sum_replace_add w v j q
  rw [← he] at hv
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun z => w (r z)), Equiv.sum_comp τ (fun z => w (Function.update v j q z))]
  have ee (x : Fin p) : (if x = z then 2 else 0) = 2 * w x := by unfold w; split <;> decide
  rw [ee, ee]
  dsimp only [w] at *
  omega

/-- A term obtained by moving the middle index up is strictly smaller,
regardless of permutations. The same holds below the interval if no
incoming source can reach that index. -/
theorem exchange_lt (m : MonomialOrder.{0,0} (NCoord p)) (pos t : Bool)
    (s r : Fin k → Fin p) (u v : Fin l → Fin p) (i : Fin k) (j : Fin l)
    (he : s i = v j) (q : Fin p)
    (hq : s i < q ∨ ∀ z, q.val < (u z).val + (!t).toNat)
    (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l))
    (h : OnLine pos (entryExponent pos t s r + entryExponent pos (!t) u v)) :
    (entryExponent pos t (Function.update s i q) (r ∘ σ) +
        entryExponent pos (!t) u ((Function.update v j q) ∘ τ)) ≺[chainOrderWith m]
      (entryExponent pos t s r + entryExponent pos (!t) u v) := by
  let d := entryExponent pos t (Function.update s i q) (r ∘ σ) +
    entryExponent pos (!t) u ((Function.update v j q) ∘ τ)
  let e := entryExponent pos t s r + entryExponent pos (!t) u v
  have hd : d.degree = e.degree := by simp only [d, e, map_add, entryExponent_degree]
  have hs : signedLength pos d = signedLength pos e :=
    signedLength_exchange pos t s r u v i j he q σ τ
  by_cases h' : OnLine pos d
  · have hq' : s i < q := by
      rcases hq with hq | hq
      · exact hq
      · have hv := (entryExponent_onLine_iff _ _ _ _).mp ((onLine_add _ _ _).mp h').2 (τ.symm j)
        simp only [Function.comp_apply, Equiv.apply_symm_apply, Function.update_self] at hv
        exact (not_lt_of_ge hv (hq _)).elim
    rw [(signedLength_eq_iff pos _).mpr h', (signedLength_eq_iff pos _).mpr h] at hs
    have hc := endpointCount_exchange pos t s r u v i j he q σ τ h h'
    apply (chainOrderWith_lt_iff m _ _).mpr
    refine .inr ⟨hd, .inr ⟨by exact_mod_cast hs, .inl ⟨q, ?_, ?_⟩⟩⟩
    · intro z hz
      simpa only [ite_eq_right (hq'.trans hz).ne, ite_eq_right hz.ne, add_zero] using hc z
    · have hh := hc q
      rw [ite_eq_right hq'.ne, ite_eq_left rfl, add_zero] at hh
      rw [hh]
      exact Nat.lt_add_of_pos_right (by decide)
  · exact precedes_of_offLine m hd hs h' h

end SymFun.HookRibbon.Circular
