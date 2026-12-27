import StanleyConj.HookRibbonInitialMaximalDiagonals
import StanleyConj.HookRibbonInitialPrimeTransfer

/-!
# A common splitting polynomial for both squares

Codex, `bdd_circular_facets.md` §2, Lemma 3 at 52e4bc7 (unpublished).
The product of the maximal diagonal determinants has the required
vanishing order for every window. We combine this with the trace
criterion and a finite sum argument.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset Matrix MvPolynomial

variable {p q : ℕ} {R E : Type} [CommRing R] [Fact q.Prime]

/-- The product of the maximal diagonal minors in one block. -/
def diagProduct (A : Matrix (Fin p) (Fin p) R) :=
  ∏ d ∈ diagIndices p, (A.submatrix (diagList p d).row (diagList p d).col).det

/-- The single product used for the two matrices. -/
def splitProduct (A : Bool → Matrix (Fin p) (Fin p) R) := ∏ t, diagProduct (A t)

/-- At the pivot the vanishing order is at least the cardinality
of the normal set. The two blocks need no relation to each other. -/
theorem RankWindow.product_order (W : RankWindow p) (A : Bool → Matrix (Fin p) (Fin p) R) :
    splitProduct A ∈ chartIdeal (W.pivot (A W.t)) (W.errors (A W.t) ^ W.normal.card) := by
  have h : diagProduct (A W.t) ∈ chartIdeal (W.pivot (A W.t))
      (W.errors (A W.t) ^ W.normal.card) := by
    refine ⟨∑ d ∈ diagIndices p, (diagList p d).n,?_⟩
    rw [← W.normal_count, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
      diagProduct,← prod_mul_distrib]
    exact Ideal.prod_mem_prod fun d _ => W.slice_order (diagList p d) _
  rw [splitProduct,← mul_prod_erase _ _ (mem_univ W.t)]
  exact Ideal.mul_mem_right _ _ h

/-- Each saturated rank ideal is stable for the same trace on the
two matrices, for every residue b below q. -/
theorem RankWindow.traceStable (W : RankWindow p)
    (A : Bool → Matrix (Fin p) (Fin p) (MvPolynomial E (ZMod q)))
    {b : E →₀ ℕ} (hb : ∀ i, b i < q) :
    TraceStable b (splitProduct A) (W.relations (A W.t)) :=
  traceStable_chart hb _ _ W.normal (W.errorAt (A W.t)) (W.product_order A)

/-- Compatibility and avoidance hold for every finite sum of
compatible ideals avoiding S. -/
theorem traceStable_sum {ι : Type} {m : MonomialOrder E} {S : Finset E}
    {b : E →₀ ℕ} {F : MvPolynomial E (ZMod q)} (hf : F ≠ 0)
    (hb : (q-1) • m.degree F = b) (s : Finset ι)
    (J : ι → Ideal (MvPolynomial E (ZMod q)))
    (h : ∀ i ∈ s, TraceStable b F (J i) ∧ AvoidsPlane m S (J i)) :
    TraceStable b F (s.sup J) ∧ AvoidsPlane m S (s.sup J) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sup_empty]
    constructor
    · intro f he
      rw [Ideal.mem_bot] at he ⊢
      ext
      simp [he,coeff_primeTrace]
    · exact fun _ hg hn => (hn (Ideal.mem_bot.mp hg)).elim
  | @insert i s hi ih =>
    rw [sup_insert]
    obtain ⟨h₁,h₂⟩ := h i (mem_insert_self _ _)
    obtain ⟨h₃,h₄⟩ := ih fun j hj => h _ (mem_insert_of_mem hj)
    exact ⟨h₁.sup h₃,h₂.sup h₄ h₁ h₃ hf hb⟩

/-- An integral system of equations transfers to characteristic
zero if each generator belongs to an individual compatible ideal.
Only finitely many such memberships are used in any one relation. -/
theorem avoidsPlane_system {m : MonomialOrder E} {S : Finset E} (bound : ℕ)
    (G : Set (MvPolynomial E ℤ))
    (h : ∀ q : ℕ, ∀ [_inst : Fact q.Prime], bound < q → ∃ (b : E →₀ ℕ) (F : MvPolynomial E (ZMod q)),
      F ≠ 0 ∧ (q-1) • m.degree F = b ∧
      ∀ g ∈ G, ∃ J : Ideal (MvPolynomial E (ZMod q)),
        TraceStable b F J ∧ AvoidsPlane m S J ∧ MvPolynomial.map (Int.castRingHom _) g ∈ J) :
    AvoidsPlane m S (integerExtension (Ideal.span G) ℂ) := by
  apply avoidsPlane_complex bound
  intro q inst hq f hf hn hs
  obtain ⟨b,F,hf',hb,hg⟩ := h q hq
  choose J hj using fun g : G => hg g g.property
  suffices ∃ s : Finset G, f ∈ s.sup J by
    obtain ⟨s,hs'⟩ := this
    exact (traceStable_sum hf' hb s J fun g _ => ⟨(hj g).1,(hj g).2.1⟩).2 _ hs' hn hs
  clear hn hs
  classical
  rw [integerExtension,Ideal.map_span] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,hm,rfl⟩ := hx
    exact ⟨{⟨g,hm⟩},by rw [sup_singleton]; exact (hj _).2.2⟩
  | zero => exact ⟨∅,Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,hx⟩ := hx
    obtain ⟨t,hy⟩ := hy
    exact ⟨s ∪ t,by rw [sup_union]; exact Submodule.mem_sup.mpr ⟨_,hx,_,hy,rfl⟩⟩
  | smul c x _ hx =>
    obtain ⟨s,hx⟩ := hx
    exact ⟨s,Ideal.mul_mem_left _ c hx⟩

end SymFun.HookRibbon.Circular
