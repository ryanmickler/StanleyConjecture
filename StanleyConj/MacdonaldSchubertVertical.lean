import StanleyConj.MacdonaldSchubertSquarefree

/-!
# Vertical strips in the ordered expansion

Our *Individual Schubert contributions for a hook input*, 23 December
2026 (unpublished), "Positions and support". Sorting the labels in the
squarefree multiplication rule gives a vertical strip in Young diagram
notation. The argument allows padding and puts no symmetry condition on
the polynomial being multiplied.
-/

noncomputable section
open Finset MvPolynomial KnopInterp MacCongruence YoungDiagram
namespace SymFun.ColumnSplit.Schubert

variable {n : ℕ} {ρ lam : YoungDiagram} {f g : Alphabet n}

/-- Some ordered coordinate of this partition has nonzero value. -/
def Appears (lam : YoungDiagram) (f : Alphabet n) : Prop :=
  lam.length ≤ n ∧ ¬ OrbitZero (ydFun n lam) f

/-- A scalar multiple cannot introduce a new partition. -/
theorem Appears.of_smul {c : QQt} (h : Appears lam (c • f)) : Appears lam f :=
  ⟨h.1, fun hz => h.2 (hz.smul c)⟩

/-- A partition in the support of a sum occurs in a summand. -/
theorem Appears.of_add (h : Appears lam (f+g)) : Appears lam f ∨ Appears lam g := by
  by_cases hz : OrbitZero (ydFun n lam) f
  · exact Or.inr ⟨h.1,fun ht => h.2 (hz.add ht)⟩
  exact Or.inl ⟨h.1,hz⟩

/-- An appearing label of a finite sum occurs in at least one term. -/
theorem Appears.of_sum {ι : Type*} {s : Finset ι} {p : ι → Alphabet n}
    (h : Appears lam (∑ i ∈ s, p i)) : ∃ i ∈ s, Appears lam (p i) := by
  by_contra! hn
  exact h.2 (OrbitZero.sum fun i hi => by_contra fun hh => hn i hi ⟨h.1,hh⟩)

/-- In at most one full turn, each part is incremented at most once.
The first `n+1-j` slots have not yet been incremented. -/
theorem unstar_parts (β : Fin (n+1) → ℕ) {j : ℕ} (hj : j ≤ n+1) :
    ∃ σ : Equiv.Perm (Fin (n+1)), ∀ i,
      unstar^[j] β i = β (σ i) + if n+1 ≤ i.val+j then 1 else 0 := by
  induction j with
  | zero =>
    refine ⟨Equiv.refl _,fun i => ?_⟩
    rw [Function.iterate_zero_apply, ite_eq_right (by omega), add_zero]; rfl
  | succ j ih =>
    obtain ⟨σ,hσ⟩ := ih (by omega)
    refine ⟨(finRotate (n+1)).trans σ, fun i => ?_⟩
    rw [Function.iterate_succ_apply', Equiv.trans_apply, unstar]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.snoc_last, finRotate_last, hσ, ite_eq_right (by simp; omega), add_zero,
        ite_eq_left (by simp)]
    · rw [Fin.snoc_castSucc, hσ, show finRotate (n+1) k.castSucc = k.succ from
        finRotate_of_lt k.isLt, Fin.val_succ, Fin.val_castSucc]
      rw [show k.val + 1 + j = k.val + (j+1) by omega]

/-- A componentwise bound implies the threshold counts used by
Knop's containment criterion. -/
theorem contained_of_le {α β : Fin n → ℕ} (h : ∀ i, α i ≤ β i) : Contained α β := by
  intro x
  refine sum_le_sum fun i _ => ?_
  have := h i
  split_ifs <;> omega

/-- The Young diagram obtained by sorting the source label is exactly
a vertical predecessor of the output, with the prescribed strip size. -/
theorem unstar_vertical {β : Fin (n+1) → ℕ} {j : ℕ} (hj : j ≤ n+1)
    (hl : lam.length ≤ n+1) (ho : InOrbit (ydFun (n+1) lam) (unstar^[j] β)) :
    lam ∈ vStrips (ydOfFun (sortC β) (antitone_sortC β)) j := by
  let ρ := ydOfFun (sortC β) (antitone_sortC β)
  have hr : ρ.length ≤ n+1 := length_ydOfFun_le _
  have hr' : InOrbit (ydFun (n+1) ρ) β := by
    rw [show ydFun (n+1) ρ = _ from ydFun_ydOfFun (antitone_sortC β)]
    exact inOrbit_sortC _
  have hd (k : ℕ) : size (unstar^[k] β) = size β + k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← size_star (unstar_last _), star_unstar, ih, Nat.add_assoc]
  obtain ⟨σ,he⟩ := unstar_parts β hj
  obtain ⟨τ,hτ⟩ := ho
  obtain ⟨π,hπ⟩ := hr'.comp_perm σ
  have hw (i : Fin (n+1)) :
      ydFun _ lam (τ i) = ydFun _ ρ (π i) + if n+1 ≤ i.val+j then 1 else 0 := by
    change (ydFun (n+1) lam ∘ τ) i = (ydFun (n+1) ρ ∘ π) i + _
    rw [← hτ, he, ← hπ]; rfl
  rw [SchurFacts.mem_vStrips_iff]
  refine ⟨?_,le_of_contained_ydFun hr ?_,?_⟩
  · rw [← size_ydFun hl, ← size_ydFun hr, ← size_comp_perm (ydFun _ lam) τ, ← hτ,
      hd, size_eq_of_inOrbit hr']
  · intro x
    rw [← geCount_comp_perm (ydFun _ ρ) π, ← geCount_comp_perm (ydFun _ lam) τ]
    exact contained_of_le (fun i => by simp only [Function.comp_apply, hw]; omega) x
  · intro i
    by_cases hi : i < n+1
    · have hle : Contained (ydFun (n+1) lam) (fun k => ydFun (n+1) ρ k + 1) := by
        intro x
        rw [← geCount_comp_perm _ τ, ← geCount_comp_perm (fun k => ydFun (n+1) ρ k + 1) π]
        apply contained_of_le
        intro k
        simp only [Function.comp_apply, hw]
        split <;> omega
      exact le_of_contained (antitone_ydFun _ lam)
        (fun _ _ h => Nat.add_le_add_right (antitone_ydFun _ ρ h) 1) hle ⟨i,hi⟩
    rw [YoungDiagram.rowLen_eq_zero_of_length_le (hl.trans (not_lt.mp hi))]
    exact Nat.zero_le _

/-- Squarefree multiplication adds a vertical strip to some input label.
The input polynomial may be nonsymmetric and inhomogeneous. -/
theorem Appears.squarefree {I : Finset (Fin n)}
    (h : Appears lam ((∏ i ∈ I, X i) * f)) :
    ∃ ρ, Appears ρ f ∧ lam ∈ vStrips ρ I.card := by
  cases n with
  | zero =>
    have he : I = ∅ := eq_empty_iff_forall_notMem.mpr fun i => Fin.elim0 i
    rw [he, prod_empty, one_mul] at h
    exact ⟨lam,h,by simp [SchurFacts.mem_vStrips_iff,he]⟩
  | succ n =>
    obtain ⟨β,hβ,ho⟩ := squarefree_source I h.2
    refine ⟨_,⟨length_ydOfFun_le (antitone_sortC β),?_⟩,
      unstar_vertical (by simpa using card_le_univ I) h.1 ho⟩
    rw [ydFun_ydOfFun]
    exact fun hz => hβ (fun γ hγ => hz γ ((inOrbit_sortC β).trans hγ))

/-- The same vertical bound holds after shifting any subset of the
letters of an elementary symmetric function by `q`. -/
theorem Appears.elementary {j : ℕ} {B : Finset (Fin n)}
    (h : Appears lam (shiftOp macQ B (toPoly n (eFun j)) * f)) :
    ∃ ρ, Appears ρ f ∧ lam ∈ vStrips ρ j := by
  rw [toPoly_eFun, esymm, map_sum, sum_mul] at h
  obtain ⟨I,hI,hp⟩ := h.of_sum
  have he (i : Fin n) : shiftOp macQ B (X i) = C (if i ∈ B then macQ else 1) * X i := by
    rw [shiftOp_X]; split <;> simp
  rw [map_prod] at hp
  simp_rw [he] at hp
  rw [prod_mul_distrib, ← map_prod, mul_assoc, ← smul_eq_C_mul] at hp
  rw [← (mem_powersetCard.mp hI).2]
  exact hp.of_smul.squarefree

end SymFun.ColumnSplit.Schubert
