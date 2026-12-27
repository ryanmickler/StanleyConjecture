import StanleyConj.HookRibbonInitialDiagonal
import StanleyConj.HookRibbonPivotInitial

/-!
# Leading monomials of the rank minors

Codex, `bdd_circular_chains.md`, §2, Lemma 3, at 52e4bc7. The
determinant is taken in the full matrix, including off-line terms. Its
membership in the two-pivot ideal follows by expansion down to the first
excluded size. This also proves membership in the reduced ideal.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial
open scoped MonomialOrder

variable {p k a b : ℕ}

/-- The full rank minor with columns `s` and rows `r` in the indexing
of a chosen line and colour. On the negative line both lists reverse. -/
def rankMinor (pos t : Bool) (s r : Fin k → Fin p) : MvPolynomial (NCoord p) ℂ :=
  (Matrix.of fun i j => (X (lineEntry pos t (s j) (r i)) : MvPolynomial (NCoord p) ℂ)).det

/-- If the minors of size `n` belong to an ideal, so do all larger
minors. An indexing list with repetitions gives determinant zero. -/
theorem larger_minor_mem {R : Type*} [CommRing R] (I : Ideal R) (A : Matrix (Fin p) (Fin p) R)
    {n : ℕ} (h : ∀ r s : Fin n → Fin p, Function.Injective r → Function.Injective s →
      (A.submatrix r s).det ∈ I) (hk : n ≤ k) (r s : Fin k → Fin p) :
    (A.submatrix r s).det ∈ I := by
  induction k, hk using Nat.le_induction with
  | base =>
    by_cases hr : Function.Injective r
    · by_cases hs : Function.Injective s
      · exact h r s hr hs
      · unfold Function.Injective at hs
        push Not at hs
        obtain ⟨i,j,he,hn⟩ := hs
        rw [Matrix.det_zero_of_column_eq hn (by intro z; simp [he])]
        exact I.zero_mem
    · unfold Function.Injective at hr
      push Not at hr
      obtain ⟨i,j,he,hn⟩ := hr
      rw [Matrix.det_zero_of_row_eq hn (by funext z; simp [he])]
      exact I.zero_mem
  | succ k _ ih =>
    rw [Matrix.det_succ_row_zero]
    refine I.sum_mem fun j _ => I.mul_mem_left _ ?_
    exact ih (r ∘ Fin.succ) (s ∘ j.succAbove)

/-- All excluded minors of both matrices belong to the scheme fibre,
in either orientation. Only first excluded minors are used as inputs. -/
theorem rankMinor_mem_fibre (pos t : Bool) (s r : Fin k → Fin (a+b+1))
    (hk : lineRank a b pos t < k) : rankMinor pos t s r ∈ Pivot.fibreIdeal a b := by
  have hA := larger_minor_mem (Pivot.fibreIdeal a b) (Pivot.first _) (k := k)
    (n := a+1) (Pivot.first_minor_mem (a := a) (b := b))
  have hB := larger_minor_mem (Pivot.fibreIdeal a b) (Pivot.second _) (k := k)
    (n := b+1) (Pivot.second_minor_mem (a := a) (b := b))
  cases pos <;> cases t
  · exact hB hk (fun i => (r i).rev) (fun j => (s j).rev)
  · exact hA hk (fun i => (r i).rev) (fun j => (s j).rev)
  · exact hA hk r s
  · exact hB hk r s

/-- A minor of size exceeding the rank bound vanishes on the reduced
circular complex. This does not require triangularity. -/
theorem rankMinor_mem (pos t : Bool) (s r : Fin k → Fin (a+b+1))
    (hk : lineRank a b pos t < k) : rankMinor pos t s r ∈ Zideal a b :=
  pivotFibre_le_Zideal a b (rankMinor_mem_fibre pos t s r hk)

/-- The degree of the product of the entries is their exponent sum. -/
theorem degree_entryProduct (m : MonomialOrder.{0,0} (NCoord p)) (pos t : Bool)
    (s r : Fin k → Fin p) :
    m.degree (∏ i, (X (lineEntry pos t (s i) (r i)) : MvPolynomial (NCoord p) ℂ)) =
      entryExponent pos t s r := by
  rw [m.degree_prod (fun _ _ => X_ne_zero _)]
  simp only [MonomialOrder.degree_X, entryExponent]

/-- A determinant is monic with its main diagonal as leading term
whenever every nonidentity permutation gives a smaller exponent.
This applies to full squares as well as the triangular line tests. -/
theorem rankMinor_diagonal_of_lt (M : MonomialOrder.{0,0} (NCoord p)) (pos t : Bool)
    {s r : Fin k → Fin p}
    (hperm : ∀ σ : Equiv.Perm (Fin k), σ ≠ 1 →
      entryExponent pos t s (r ∘ σ) ≺[M] entryExponent pos t s r) :
    M.degree (rankMinor pos t s r) = entryExponent pos t s r ∧
      M.Monic (rankMinor pos t s r) := by
  classical
  by_cases hk : k = 0
  · subst k
    simp [rankMinor, entryExponent]
  let P := fun σ : Equiv.Perm (Fin k) =>
    ∏ i, (X (lineEntry pos t (s i) (r (σ i))) : MvPolynomial (NCoord p) ℂ)
  let T := fun σ : Equiv.Perm (Fin k) => C ((Equiv.Perm.sign σ : ℤ) : ℂ) * P σ
  have hP : M.degree (P 1) = entryExponent pos t s r := degree_entryProduct M pos t s r
  have hp : M.Monic (P 1) := MonomialOrder.Monic.prod fun _ _ => M.monic_X
  have hdet : rankMinor pos t s r = P 1 + ∑ σ ∈ univ.erase 1, T σ := by
    rw [rankMinor, Matrix.det_apply']
    have he : T 1 = P 1 := by simp [T]
    rw [← he, add_sum_erase _ T (mem_univ _)]
    refine sum_congr rfl fun σ _ => ?_
    simp only [T, P, Matrix.of_apply, map_intCast]
  have hz : M.degree (P 1) ≠ 0 := by
    rw [hP]
    intro he
    apply hk
    rw [← entryExponent_degree pos t s r, he, map_zero]
  have hlt : M.degree (∑ σ ∈ univ.erase 1, T σ) ≺[M] M.degree (P 1) := by
    apply lt_of_le_of_lt M.degree_sum_le
    have hb : ⊥ < M.toSyn (M.degree (P 1)) := by
      rw [M.bot_eq_zero, M.toSyn_lt_iff_ne_zero]
      exact fun h => hz ((M.toSyn_eq_zero_iff _).mp h)
    apply (Finset.sup_lt_iff hb).mpr
    intro σ hσ
    have he : M.degree (P σ) = entryExponent pos t s (r ∘ σ) :=
      degree_entryProduct M pos t s (r ∘ σ)
    apply lt_of_le_of_lt M.degree_mul_le
    rw [M.degree_C, zero_add, hP, he]
    exact hperm σ (mem_erase.mp hσ).1
  rw [hdet, M.degree_add_of_lt hlt, hP]
  exact ⟨rfl, (M.leadingCoeff_add_of_lt hlt).trans hp⟩

/-- **Diagonal leading term for the rank minors.** In both colours
of both triangles the full minor is monic with the prescribed diagonal
exponent. The result allows every final tie order. -/
theorem rankMinor_diagonal (m : MonomialOrder.{0,0} (NCoord p)) (pos t : Bool)
    {s r : Fin k → Fin p} (hs : StrictMono s) (hr : StrictMono r)
    (h : ∀ i, (s i).val + t.toNat ≤ (r i).val) :
    (chainOrderWith m).degree (rankMinor pos t s r) = entryExponent pos t s r ∧
      (chainOrderWith m).Monic (rankMinor pos t s r) := by
  exact rankMinor_diagonal_of_lt _ _ _ (entryExponent_perm_lt m pos t hs hr h)

end SymFun.HookRibbon.Circular
