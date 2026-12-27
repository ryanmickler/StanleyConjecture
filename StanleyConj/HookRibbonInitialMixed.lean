import StanleyConj.HookRibbonInitialStraighten
import StanleyConj.HookRibbonInitialOutside

/-!
# Mixed chains give leading terms in the scheme fibre ideal

Codex, `bdd_circular_chains.md`, §2, Lemma 3, at 52e4bc7. Work modulo
both the fibre ideal and the span of smaller monomials. This uses the
full contractions directly, including the terms that would have been
zero on restriction to one line.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Function
open scoped MonomialOrder

variable {a b k l : ℕ} {σ : Type}

/-- For a nonconstant monomial, the polynomials strictly below it
form a complex vector subspace. -/
def belowExponent (m : MonomialOrder.{0,0} σ) {E : σ →₀ ℕ} (hE : E ≠ 0) :
    Submodule ℂ (MvPolynomial σ ℂ) where
  carrier := {f | m.degree f ≺[m] E}
  zero_mem' := by
    change m.degree (0 : MvPolynomial σ ℂ) ≺[m] E
    rw [m.degree_zero, map_zero, m.toSyn_lt_iff_ne_zero]
    exact fun h => hE ((m.toSyn_eq_zero_iff _).mp h)
  add_mem' := fun hf hg => m.degree_add_le.trans_lt (sup_lt_iff.mpr ⟨hf,hg⟩)
  smul_mem' := fun _ _ hf => m.degree_smul_le.trans_lt hf

/-- If a monic polynomial vanishes modulo an ideal and smaller terms,
the ideal contains a monic polynomial with the same leading exponent. -/
theorem monic_mem_of_mem_sup_below (m : MonomialOrder.{0,0} σ)
    {I : Ideal (MvPolynomial σ ℂ)} {E : σ →₀ ℕ} {hE : E ≠ 0}
    {P : MvPolynomial σ ℂ} (hm : m.Monic P) (he : m.degree P = E)
    (h : P ∈ I.restrictScalars ℂ ⊔ belowExponent m hE) :
    ∃ f ∈ I, m.Monic f ∧ m.degree f = E := by
  obtain ⟨f,hf,g,hg,hfg⟩ := Submodule.mem_sup.mp h
  have hlt : m.degree (-g) ≺[m] m.degree P := by
    rw [he]
    exact (belowExponent m hE).neg_mem hg
  have eq : f = P + -g := by rw [← hfg, add_neg_cancel_right]
  refine ⟨f,hf,?_⟩
  rw [eq]
  exact ⟨(m.leadingCoeff_add_of_lt hlt).trans hm, (m.degree_add_of_lt hlt).trans he⟩


/-- The order-independent part of the mixed argument. The two
diagonals must be monic leading terms. It suffices that every
outside product has all its permutation terms below the original
pair of diagonals. This applies to both orders of the circular notes. -/
theorem mixed_initial_of_lt (M : MonomialOrder.{0,0} (NCoord (a+b+1)))
    (pos t : Bool) {s r : Fin k → Fin (a+b+1)} {u v : Fin l → Fin (a+b+1)}
    (hs : Injective s) (hv : Injective v)
    (hA : M.degree (rankMinor pos t s r) = entryExponent pos t s r ∧
      M.Monic (rankMinor pos t s r))
    (hB : M.degree (rankMinor pos (!t) u v) = entryExponent pos (!t) u v ∧
      M.Monic (rankMinor pos (!t) u v))
    {W : Finset (Fin (a+b+1))} (hsW : ∀ i, s i ∈ W) (hvW : ∀ j, v j ∈ W)
    (hcard : W.card < k + l)
    (hout : ∀ c ∈ shared s v, ∀ x : Fin (a+b+1) → Fin (a+b+1),
      (∀ z ∈ shared s v, x z ∈ W) → ∀ q ∉ W, ∀ σ τ,
      mixedExponent pos t s r u v (update x c q) σ τ ≺[M]
        (entryExponent pos t s r + entryExponent pos (!t) u v)) :
    ∃ f ∈ Pivot.fibreIdeal a b, M.Monic f ∧
      M.degree f = entryExponent pos t s r + entryExponent pos (!t) u v := by
  let E := entryExponent pos t s r + entryExponent pos (!t) u v
  have hE : E ≠ 0 := by
    intro h
    have he := congrArg Finsupp.degree h
    simp only [E, map_add, entryExponent_degree, map_zero] at he
    omega
  apply monic_mem_of_mem_sup_below M (hE := hE) (hA.2.mul hB.2)
  · rw [M.degree_mul hA.2.ne_zero hB.2.ne_zero, hA.1, hB.1]
  refine mixedProduct_mem_of_outside pos t r u hs hv hsW hvW hcard _
    (fun f hf => Submodule.mem_sup_left hf) ?_
  intro c hc x hx q hq
  apply Submodule.mem_sup_right
  by_cases hz : mixedProduct pos t s r u v (update x c q) = 0
  · rw [hz]
    exact Submodule.zero_mem _
  change M.degree (mixedProduct pos t s r u v (update x c q)) ≺[M] E
  unfold mixedProduct at hz ⊢
  obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp hz
  obtain ⟨σ,hσ⟩ := degree_rankMinor_perm M _ _ _ _ hf
  obtain ⟨τ,hτ⟩ := degree_rankMinor_perm M _ _ _ _ hg
  rw [M.degree_mul hf hg, hσ, hτ]
  exact hout c hc x hx q hq σ τ

/-- **Mixed part of Lemma 3 for ordered lists.** If the two middle
lists fit in an interval with fewer positions than their combined
length, their diagonal product leads a monic relation in the fibre
ideal. The lower boundary need only exclude incoming targets, and
there is no restriction on the size of the overlap. -/
theorem mixed_interval_initial_fibre (m : MonomialOrder.{0,0} (NCoord (a+b+1)))
    (pos t : Bool) {s r : Fin k → Fin (a+b+1)} {u v : Fin l → Fin (a+b+1)}
    (hs : StrictMono s) (hr : StrictMono r) (hu : StrictMono u) (hv : StrictMono v)
    (h₁ : ∀ i, (s i).val + t.toNat ≤ (r i).val)
    (h₂ : ∀ i, (u i).val + (!t).toNat ≤ (v i).val)
    {W : Finset (Fin (a+b+1))} (hsW : ∀ i, s i ∈ W) (hvW : ∀ j, v j ∈ W)
    (hcard : W.card < k + l)
    (hside : ∀ q ∉ W, (∀ z ∈ W, z < q) ∨ ∀ w, q.val < (u w).val + (!t).toNat) :
    ∃ f ∈ Pivot.fibreIdeal a b, (chainOrderWith m).Monic f ∧
      (chainOrderWith m).degree f = entryExponent pos t s r + entryExponent pos (!t) u v := by
  let E := entryExponent pos t s r + entryExponent pos (!t) u v
  have hon : OnLine pos E := (onLine_add _ _ _).mpr
    ⟨(entryExponent_onLine_iff _ _ _ _).mpr h₁, (entryExponent_onLine_iff _ _ _ _).mpr h₂⟩
  have hA := rankMinor_diagonal m pos t hs hr h₁
  have hB := rankMinor_diagonal m pos (!t) hu hv h₂
  refine mixed_initial_of_lt _ pos t hs.injective hv.injective hA hB hsW hvW hcard ?_
  intro c hc x hx q hq σ τ
  exact mixedExponent_outside_lt m pos t r u hs.injective hv.injective hsW hc hx
    (hside q hq) σ τ hon

end SymFun.HookRibbon.Circular
