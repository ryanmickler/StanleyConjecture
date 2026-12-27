import StanleyConj.HookRibbonInitialChainLayers

/-!
# The integral system of forbidden minors

Codex, `bdd_circular_facets.md` §2, Lemma 3 and §4 at 52e4bc7
(unpublished). For a prescribed support take all strictly increasing
minors whose sizes have no chain witness in their rectangle. We prove
that every monomial on the support is standard for the sum of their
ideals in characteristic zero.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix MvPolynomial
open scoped MonomialOrder

variable {p k : ℕ} {S : Finset (LSite p)} {t corner : Bool} {l u : ℕ}

/-- Forbidden increasing minors of the two generic matrices over
the integers. All thresholds in the chain test are inclusive. -/
def forbiddenMinors (S : Finset (LSite p)) : Set (MvPolynomial (NCoord p) ℤ) :=
  {g | ∃ (t corner : Bool) (l u k : ℕ) (s r : Fin k → Fin p),
    StrictMono s ∧ StrictMono r ∧ (∀ i, inLineRect corner l u (s i) (r i)) ∧
    ¬ rectChain S t corner l u k ∧ g = ((sqVariables ℤ p t).submatrix r s).det}

/-- Extension of the integral system to the given coefficient ring. -/
def windowIdeal (S : Finset (LSite p)) (K : Type) [CommRing K] :=
  integerExtension (Ideal.span (forbiddenMinors S)) K

/-- Turn a forbidden minor of size k into a window with rank bound
k−1. Existence of the index lists ensures that the pivot fits. -/
theorem window_of_forbidden {s r : Fin k → Fin p} (hs : StrictMono s) (hr : StrictMono r)
    (h : ∀ i, inLineRect corner l u (s i) (r i)) (hn : ¬ rectChain S t corner l u k) :
    ∃ W : RankWindow p, W.Fits S ∧ W.t = t ∧ W.r < k ∧
      (∀ j, W.l ≤ (s j).val ∧ (s j).val < W.cols) ∧ (∀ i, (r i).val < W.rows) := by
  have hk : 0 < k := by
    by_contra! h0
    exact hn ⟨∅,empty_subset _,by simp [IsChain],by simp; omega,by simp⟩
  let rows := if corner then min p (u+1) else p
  let cols := if corner then p else min p (u+1)
  have hb (i) : l ≤ (s i).val ∧ (s i).val < cols ∧ (r i).val < rows := by
    obtain ⟨h₁,h₂⟩ := h i
    cases corner <;> simp only [rows,cols,Bool.false_eq_true,↓reduceIte] at h₂ ⊢ <;> omega
  have hkr : k ≤ rows := by
    rw [← card_range rows,← Fintype.card_fin k,← card_univ]
    apply card_le_card_of_injOn (fun i => (r i).val)
    · exact fun i _ => mem_range.mpr (hb i).2.2
    · exact fun _ _ _ _ he => hr.injective (Fin.ext he)
  have hkc : k ≤ cols-l := by
    rw [← Nat.card_Ico,← Fintype.card_fin k,← card_univ]
    apply card_le_card_of_injOn (fun i => (s i).val)
    · exact fun i _ => mem_Ico.mpr ⟨(hb i).1,(hb i).2.1⟩
    · exact fun _ _ _ _ he => hs.injective (Fin.ext he)
  let W : RankWindow p := ⟨t,l,rows,cols,k-1,by unfold rows; split <;> omega,
    by unfold cols; split <;> omega,by omega,by omega,by cases corner <;> simp [rows,cols]⟩
  refine ⟨W,?_,rfl,Nat.sub_lt hk one_pos,fun j => ⟨(hb j).1,(hb j).2.1⟩,fun i => (hb i).2.2⟩
  intro C hc ht
  by_contra! hle
  change k-1 < C.card at hle
  obtain ⟨B,hbc,hcard⟩ := exists_subset_card_eq (s := C) (n := k) (by omega)
  apply hn
  refine ⟨B,hbc.trans (hc.trans (filter_subset _ _)),Tours.subchain ht hbc,hcard,?_⟩
  intro e he
  obtain ⟨_,h₁,h₂,h₃⟩ := (mem_filter.mp (hc (hbc he))).2
  change e.tgt.val < rows at h₁
  change e.src.val < cols at h₃
  refine ⟨h₂,?_⟩
  cases corner <;> simp only [rows,cols,Bool.false_eq_true,↓reduceIte] at h₁ h₃ ⊢ <;> omega

/-- The same minor after extension of coefficients. -/
theorem map_sqMinor (K : Type) [CommRing K] (t : Bool) (s r : Fin k → Fin p) :
    MvPolynomial.map (Int.castRingHom K) ((sqVariables ℤ p t).submatrix r s).det =
      ((sqVariables K p t).submatrix r s).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j : 1
  exact MvPolynomial.map_X _ _

/-- **Simultaneous standard monomials.** The prescribed support is
standard for the sum of all forbidden rectangle ideals, over ℂ. -/
theorem windowIdeal_avoids (S : Finset (LSite p)) :
    let T := S.image (lineCoord true)
    AvoidsPlane (sqOrder T) T (windowIdeal S ℂ) := by
  intro T
  apply avoidsPlane_system p
  intro q inst hq
  let A := sqVariables (ZMod q) p
  let F := splitProduct A
  let b := (q-1) • (sqOrder T).degree F
  obtain ⟨hf,hd⟩ := splitProduct_degree (ZMod q) T
  have hb (i) : b i < q := by
    change ((q-1) • (sqOrder T).degree (splitProduct (sqVariables (ZMod q) p))) i < q
    rw [Finsupp.smul_apply,smul_eq_mul,hd,mul_one]
    omega
  refine ⟨b,F,hf,rfl,?_⟩
  rintro _ ⟨t,c,l,u,k,s,r,hs,hr,h,hn,rfl⟩
  obtain ⟨W,hw,rfl,hk,hc,hr'⟩ := window_of_forbidden hs hr h hn
  let i : Fin k := ⟨W.r,hk⟩
  let _ : Nonempty (NCoord p) := ⟨sqCell W.t (r i) (s i)⟩
  refine ⟨W.relations (A W.t),W.traceStable A hb,hw.avoids hq,?_⟩
  rw [map_sqMinor]
  exact W.minor_mem _ s r hk hc hr'

end SymFun.HookRibbon.Circular
