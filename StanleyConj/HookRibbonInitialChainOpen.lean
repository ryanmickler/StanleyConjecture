import StanleyConj.HookRibbonInitialDrop
import StanleyConj.HookRibbonInitialContraction

/-!
# Simultaneous nonvanishing of the chain minors

Codex, `bdd_circular_facets.md` §4 before (4), at 52e4bc7 (unpublished).
We may require every minor with a diagonal in the support to be nonzero,
including witnesses for all positive ranks. First restrict the
determinant to the chosen triangular line. This is essential for using
only the product comparison.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial

variable {p k : ℕ} {S : Finset (LSite p)} {pos t : Bool} {s r : Fin k → Fin p}

/-- Restrict the full minor to the specified triangle. -/
def lineMinor (pos t : Bool) (s r : Fin k → Fin p) :=
  aeval (fun c : NCoord p => if sitePos (coordSite c) = pos then
    (X c : MvPolynomial (NCoord p) ℂ) else 0) (rankMinor pos t s r)

/-- Evaluation on a point supported on the line agrees with the
ordinary determinant in local indexing. -/
theorem eval_lineMinor {x : NCoord p → ℂ} (hx : ∀ c, sitePos (coordSite c) ≠ pos → x c = 0)
    (t : Bool) (s r : Fin k → Fin p) :
    eval x (lineMinor pos t s r) = ((localBlocks pos x t).submatrix r s).det := by
  rw [← aeval_eq_eval,lineMinor,comp_aeval_apply]
  have he : (fun c : NCoord p => aeval x (if sitePos (coordSite c) = pos then
      (X c : MvPolynomial (NCoord p) ℂ) else 0)) = x := by
    funext c
    split
    next => exact aeval_X _ _
    next h => rw [map_zero,hx c h]
  rw [he,aeval_rankMinor]
  rfl

/-- Each surviving term of the restricted determinant is a
permutation using only entries in the triangle. -/
theorem lineMinor_support {e : NCoord p →₀ ℕ} (he : e ∈ (lineMinor pos t s r).support) :
    ∃ σ : Equiv.Perm (Fin k), e = entryExponent pos t s (r ∘ σ) ∧
      ∀ i, (s i).val+t.toNat ≤ (r (σ i)).val := by
  rw [mem_support_iff,lineMinor,coeff_aeval_kill] at he
  split at he
  next hon =>
    have hd : rankMinor pos t s r = ∑ σ : Equiv.Perm (Fin k),
        monomial (entryExponent pos t s (r ∘ σ)) ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      rw [rankMinor,Matrix.det_apply']
      apply sum_congr rfl
      intro σ _
      rw [entryExponent,monomial_sum_index,map_intCast]
      rfl
    rw [hd,coeff_sum] at he
    obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero he
    have heq : entryExponent pos t s (r ∘ σ) = e := by
      by_contra hn
      exact hσ (by simp [coeff_monomial,hn])
    refine ⟨σ,heq.symm,(entryExponent_onLine_iff pos t s (r ∘ σ)).mp ?_⟩
    rw [heq]
    exact hon
  next => exact (he rfl).elim

/-- The restricted determinant has minimum diagonal cost on the
main diagonal, whose coefficient is one. -/
theorem lineMinor_min (pos t : Bool) (hs : StrictMono s) (hr : StrictMono r)
    (h : ∀ i, (s i).val+t.toNat ≤ (r i).val) :
    coeff (entryExponent pos t s r) (lineMinor pos t s r) = 1 ∧
      ∀ e ∈ (lineMinor pos t s r).support, Finsupp.weight diagonalCost (entryExponent pos t s r) ≤
        Finsupp.weight diagonalCost e := by
  constructor
  · have hon := (entryExponent_onLine_iff pos t s r).mpr h
    unfold OnLine at hon
    rw [lineMinor,coeff_aeval_kill,ite_eq_left hon]
    obtain ⟨hd,hm⟩ := rankMinor_diagonal (KrullAux.someMonomialOrder _) pos t hs hr h
    rw [← hd]
    exact hm
  · intro e he
    obtain ⟨σ,rfl,hσ⟩ := lineMinor_support he
    by_cases hid : σ = 1
    · subst σ
      exact le_rfl
    have hlt := strict_rearrangement_fin (u := fun i => (s i).val + 1) (v := fun i => (r i).val + 1)
      (fun _ _ hij => Nat.succ_lt_succ (hs hij)) (fun _ _ hij => Nat.succ_lt_succ (hr hij)) σ hid
    have h₁ := diagonalCost_add (entryExponent pos t s r)
    have h₂ := diagonalCost_add (entryExponent pos t s (r ∘ σ))
    rw [entryExponent_degree,entryExponent_productScore pos t s r h] at h₁
    rw [entryExponent_degree,entryExponent_productScore pos t s (r ∘ σ) hσ] at h₂
    simp only [Function.comp_apply] at h₂
    omega

/-- A restricted minor witnessed by a chain in the chosen support. -/
def ChainWitness (pos : Bool) (S : Finset (LSite p)) (g : MvPolynomial (NCoord p) ℂ) : Prop :=
  ∃ (k : ℕ) (t : Bool) (s r : Fin k → Fin p), StrictMono s ∧ StrictMono r ∧
    (∀ i, (s i).val+t.toNat ≤ (r i).val) ∧
    (entryExponent pos t s r).support ⊆ S.image (lineCoord pos) ∧ g = lineMinor pos t s r

/-- Only finitely many witnesses occur, since their sources are strictly increasing. -/
theorem chainWitness_finite (pos : Bool) (S : Finset (LSite p)) :
    Set.Finite {g | ChainWitness pos S g} := by
  let T := Σ k : Fin (p+1), Bool × (Fin k.val → Fin p) × (Fin k.val → Fin p)
  let F (t : T) := lineMinor pos t.2.1 t.2.2.1 t.2.2.2
  apply (Set.finite_range F).subset
  rintro _ ⟨k,t,s,r,hs,_,_,_,rfl⟩
  have hk : k ≤ p := by simpa using Fintype.card_le_of_injective s hs.injective
  exact ⟨⟨⟨k,Nat.lt_succ_of_le hk⟩,t,s,r⟩,rfl⟩

/-- The open subset of Y on which every chain witness is nonzero. -/
def chainOpen (pos : Bool) (S : Finset (LSite p)) (Y : Set (NCoord p → ℂ)) :=
  {x ∈ Y | ∀ g, ChainWitness pos S g → eval x g ≠ 0}

/-- **Simultaneous rank-drop exclusion.** If the coordinate plane of S
lies in a diagonal limit, the same holds after imposing all nonvanishing
conditions witnessed by increasing chains in S. -/
theorem sitePlane_chainOpen {Y : Set (NCoord p → ℂ)}
    (h : sitePlane pos S ⊆ weightLimit diagonalCost Y) :
    sitePlane pos S ⊆ weightLimit diagonalCost (chainOpen pos S Y) := by
  classical
  have he (D : Finset (MvPolynomial (NCoord p) ℂ)) (hd : ∀ g ∈ D, ChainWitness pos S g) :
      sitePlane pos S ⊆ weightLimit diagonalCost {x ∈ Y | ∀ g ∈ D, eval x g ≠ 0} := by
    induction D using Finset.induction_on with
    | empty => simpa using h
    | @insert g D _ ih =>
      obtain ⟨k,t,s,r,hs,hr,hv,hsup,rfl⟩ := hd g (mem_insert_self _ _)
      obtain ⟨hc,hmin⟩ := lineMinor_min pos t hs hr hv
      have hu := sitePlane_avoid (ih fun d hh => hd d (mem_insert_of_mem hh)) hsup
        (hc.trans_ne one_ne_zero) hmin
      simpa only [Set.mem_ofPred_eq,forall_mem_insert,and_assoc,and_left_comm,and_comm] using hu
  have hu := he (chainWitness_finite pos S).toFinset (by simp)
  simpa [chainOpen] using hu

end SymFun.HookRibbon.Circular
