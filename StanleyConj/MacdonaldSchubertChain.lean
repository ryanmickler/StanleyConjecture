import StanleyConj.MacdonaldSchubertExchange

/-!
# A vanishing criterion for consecutive differences

An alternative to a characteristic identity for the row tests of *Individual
Schubert contributions for a hook input* (23 December 2026, unpublished). In
a Hecke chain with zero sum on an orbit, the last difference cannot be
supported on a single value of the last part unless all differences vanish.
The proof uses ties only in a consecutive initial segment.
-/

noncomputable section
open Finset MvPolynomial KnopInterp MacCongruence
namespace SymFun.ColumnSplit.Schubert

variable {n : ℕ}

/-- The relations satisfied by the successive differences of the
prefix shifts of a row times a symmetric polynomial. -/
structure RowChain (D : ℕ → Alphabet (n+1)) : Prop where
  move : ∀ i : Fin n, hecke macT i (D (i.val+1)) = D i.val
  fixed : ∀ (i : Fin n) (j : ℕ), i.val+1 < j → j ≤ n → hecke macT i (D j) = macT • D j

namespace RowChain
variable {D : ℕ → Alphabet (n+1)} {γ α : Fin (n+1) → ℕ} {L : ℕ}

/-- For a nonzero difference at index `j`, some part from `j`
onwards must equal the allowed last part `L`. -/
theorem suffix (h : RowChain D)
    (hl : ∀ β, InOrbit γ β → scaledCoordinate β (D n) ≠ 0 → β (Fin.last n) = L)
    {j : ℕ} (hj : j ≤ n) (hα : InOrbit γ α) (hz : scaledCoordinate α (D j) ≠ 0) :
    ∃ i, j ≤ i.val ∧ α i = L := by
  induction hj using Nat.decreasingInduction generalizing α with
  | self => exact ⟨Fin.last n,le_rfl,hl _ hα hz⟩
  | of_succ j hj ih =>
    let i : Fin n := ⟨j,hj⟩
    by_cases he : scaledCoordinate α (D (j+1)) = 0
    · have hn : scaledCoordinate (α ∘ Equiv.swap i.castSucc i.succ) (D (j+1)) ≠ 0 := by
        intro hh
        exact hz ((congrArg (scaledCoordinate α) (h.move i).symm).trans (hecke_of_zero he hh))
      obtain ⟨k,hk,ht⟩ := ih (hα.comp_perm _) hn
      refine ⟨_,?_,ht⟩
      simp only [Equiv.swap_apply_def]
      split_ifs
      · exact Nat.le_succ j
      · exact le_rfl
      · exact (Nat.le_succ j).trans hk
    obtain ⟨k,hk,ht⟩ := ih hα he
    exact ⟨k,by omega,ht⟩

/-- At a minimal contributing index with no later `L`, all earlier
parts equal `L`. An unequal part could be moved next to this index
by the symmetry to its left and then exchanged once more. -/
theorem initial (h : RowChain D)
    (hl : ∀ β, InOrbit γ β → scaledCoordinate β (D n) ≠ 0 → β (Fin.last n) = L)
    {j : ℕ} (hj : j ≤ n)
    (hm : ∀ k < j, ∀ β, InOrbit γ β → scaledCoordinate β (D k) ≠ 0 →
      ∃ i : Fin (n+1), k < i.val ∧ β i = L)
    (k : ℕ) (hk : k ≤ j) (hα : InOrbit γ α) (hz : scaledCoordinate α (D j) ≠ 0)
    (ha : ∀ i : Fin (n+1), j < i.val → α i ≠ L) : α ⟨k,by omega⟩ = L := by
  induction hk using Nat.decreasingInduction generalizing α with
  | self =>
    obtain ⟨i,hi,he⟩ := h.suffix hl hj hα hz
    rwa [show (⟨j,by omega⟩ : Fin (n+1)) = i from Fin.ext
      (le_antisymm hi (not_lt.mp fun ht => ha _ ht he))]
  | of_succ k hk ih =>
    let i : Fin n := ⟨k,by omega⟩
    let σ := Equiv.swap i.castSucc i.succ
    let β := α ∘ σ
    have hb : InOrbit γ β := hα.comp_perm _
    have ha' (u : Fin (n+1)) (hu : k+1 < u.val) : β u = α u := by
      have hu₁ : u ≠ i.castSucc := by simp [Fin.ext_iff,i]; omega
      have hu₂ : u ≠ i.succ := by simp [Fin.ext_iff,i]; omega
      exact congrArg α (Equiv.swap_apply_of_ne_of_ne hu₁ hu₂)
    have hn (he : scaledCoordinate β (D j) = 0)
        (ht : scaledCoordinate β (hecke macT i (D j)) = 0) : False := by
      have hw := exchange_zero he ht
      have heq : β ∘ σ = α := by ext u; simp [β,σ]
      exact hz (heq ▸ (show scaledCoordinate (β ∘ σ) (D j) = 0 from hw))
    by_contra hu
    have hu' : β i.succ ≠ L := by simpa [β,σ,i] using hu
    by_cases he : k+1 = j
    · subst j
      have hm' (u : Fin (n+1)) (hk' : k < u.val) : β u ≠ L := by
        rcases (show k+1 ≤ u.val from hk').eq_or_lt with hv|hv
        · rwa [show u = i.succ from Fin.ext hv.symm]
        rw [ha' u hv]
        exact ha u hv
      apply hn
      · by_contra hz'
        obtain ⟨u,hv,hw⟩ := h.suffix hl hj hb hz'
        exact hm' u hv hw
      · rw [show hecke macT i (D (k+1)) = D k from h.move i]
        by_contra hz'
        obtain ⟨u,hv,hw⟩ := hm k hk β hb hz'
        exact hm' u hv hw
    have hn' : scaledCoordinate β (D j) ≠ 0 := by
      intro hz'
      apply hn hz'
      rw [h.fixed i j (by simp [i]; omega) hj, map_smul, hz', smul_zero]
    exact hu' (ih hb hn' (fun u hv => by rw [ha' u (by omega)]; exact ha u hv))

/-- A zero sum excludes a last difference supported on just one
possible last part, including when that part has multiplicity. -/
theorem vanish (h : RowChain D)
    (hl : ∀ β, InOrbit γ β → scaledCoordinate β (D n) ≠ 0 → β (Fin.last n) = L)
    (hs : OrbitZero γ (∑ j ∈ range (n+1), D j)) :
    ∀ j ≤ n, OrbitZero γ (D j) := by
  classical
  suffices hh : OrbitZero γ (D n) by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact hh
    | of_succ k hk ih =>
      rw [← show hecke macT ⟨k,hk⟩ (D (k+1)) = D k from h.move ⟨k,hk⟩]
      exact hecke_zero ih _
  by_contra hn
  have hex : ∃ j, j ≤ n ∧ ∃ α, InOrbit γ α ∧ scaledCoordinate α (D j) ≠ 0 ∧
      ∀ i : Fin (n+1), j < i.val → α i ≠ L := by
    unfold OrbitZero at hn
    push Not at hn
    obtain ⟨α,ha,hz⟩ := hn
    exact ⟨n,le_rfl,α,ha,hz,fun i hi => by omega⟩
  let j := Nat.find hex
  obtain ⟨hj,α,hα,hz,ha⟩ := Nat.find_spec hex
  have hm (k : ℕ) (hk : k < j) (β) (hb : InOrbit γ β) (hn : scaledCoordinate β (D k) ≠ 0) :
      ∃ i : Fin (n+1), k < i.val ∧ β i = L := by
    by_contra! hn'
    exact Nat.find_min hex hk ⟨hk.le.trans hj,β,hb,hn,hn'⟩
  have hi := fun k hk => h.initial hl hj hm k hk hα hz ha
  have ht (k : ℕ) (hk : k ≤ j) :
      scaledCoordinate α (D k) = (macT⁻¹)^k * scaledCoordinate α (D 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let i : Fin n := ⟨k,by omega⟩
      have he := hecke_tie (i := i) ((hi k (by omega)).trans (hi (k+1) hk).symm) (D (k+1))
      rw [show hecke macT i (D (k+1)) = D k from h.move i, ih (by omega)] at he
      rw [pow_succ', mul_assoc, he, inv_mul_cancel_left₀ _root_.macT_ne_zero]
  have hu := hs α hα
  rw [map_sum, ← sum_subset (range_mono (show j+1 ≤ n+1 by omega)) (by
    intro k hk hk'
    by_contra hne
    obtain ⟨i,hk'',he⟩ := h.suffix hl (Nat.lt_succ_iff.mp (mem_range.mp hk)) hα hne
    exact ha i (by simp at hk'; omega) he)] at hu
  rw [sum_congr rfl (fun k hk => ht k (Nat.lt_succ_iff.mp (mem_range.mp hk))), ← sum_mul] at hu
  have hh := (mul_eq_zero.mp hu).resolve_left
    (sum_inv_pow_ne_zero _ ⟨0,mem_range.mpr (Nat.succ_pos _)⟩ id)
  exact hz ((ht j le_rfl).trans (by rw [hh,mul_zero]))

end RowChain
end SymFun.ColumnSplit.Schubert
