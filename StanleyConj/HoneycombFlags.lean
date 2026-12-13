import StanleyConj.HoneycombRows

/-!
# Duality and degree for the two row filtrations

This is the binary linear algebra of §Row annihilators in
`notes/stanley_8_5/canonical_diagram/canonical_diagram.md` (6d4d077). Successive decomposition
of one vector gives the required duality. The dimension estimate telescopes
over diagonals of the two flags, avoiding a choice of simultaneous basis.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open Finset
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {F G : ℕ → Submodule K V}

/-- Extend the annihilator filtration by the full space at step zero. -/
def flag (F : ℕ → Submodule K V) : ℕ → Submodule K (Module.Dual K V)
  | 0 => ⊤
  | k+1 => (F k).dualAnnihilator

/-- Test membership against the dual intersections at total weight a+1.
The endpoint tests are membership in F a and in G a. -/
theorem flag_test [FiniteDimensional K V] {W : Submodule K V} {a : ℕ}
    (h : ∀ i j, i+j = a+1 → flag F i ⊓ flag G j ≤ W.dualAnnihilator) :
    W ≤ F a ∧ W ≤ G a ∧ ∀ i j, i+j+1 = a → W ≤ F i ⊔ G j := by
  have hn {P : Submodule K V} (e : P.dualAnnihilator ≤ W.dualAnnihilator) : W ≤ P := by
    simpa only [Subspace.dualAnnihilator_dualCoannihilator_eq] using
      Submodule.dualCoannihilator_anti e
  refine ⟨hn (by simpa [flag] using h (a+1) 0 (by omega)),
    hn (by simpa [flag] using h 0 (a+1) (by omega)), ?_⟩
  intro i j hi
  apply hn
  rw [Submodule.dualAnnihilator_sup_eq]
  exact h (i+1) (j+1) (by omega)

/-- Inclusion for each intersection of the decreasing row flags gives
the reverse inclusion in the sum of intersections of their annihilators. -/
theorem convolution_of_flag_test {n : ℕ} {F G : ℕ → Submodule K (Rows K n)}
    {W : Submodule K (Rows K n)} {a : ℕ} (hf : Monotone F) (hg : Monotone G)
    (h : ∀ i j, i+j = a+1 → flag F i ⊓ flag G j ≤ W.dualAnnihilator) :
    W ≤ convolution K F G a := by
  obtain ⟨h₁,h₂,h₃⟩ := flag_test h
  let S := convolution K F G a
  have hs (i j : ℕ) (hi : i+j+1 = a) : S ≤ F i ⊔ G j := by
    apply iSup_le
    intro b
    by_cases hb : b.val ≤ i
    · exact inf_le_left.trans ((hf hb).trans le_sup_left)
    · exact inf_le_right.trans ((hg (show a-b.val ≤ j by omega)).trans le_sup_right)
  intro x hx
  have aux (i : ℕ) (hi : i ≤ a) : ∃ y ∈ S, x-y ∈ G (a-i) := by
    induction i with
    | zero => exact ⟨0, S.zero_mem, by simpa using h₂ hx⟩
    | succ i ih =>
      obtain ⟨y,hy,hv⟩ := ih (by omega)
      have hj : i+(a-(i+1))+1 = a := by omega
      obtain ⟨u,hu,v,hv',he⟩ := Submodule.mem_sup.mp
        (Submodule.sub_mem _ (h₃ _ _ hj hx) (hs _ _ hj hy))
      have hgu : u ∈ G (a-i) := by
        rw [eq_sub_of_add_eq he]
        exact Submodule.sub_mem _ hv (hg (by omega : a-(i+1) ≤ a-i) hv')
      have hu' : u ∈ S := Submodule.mem_iSup_of_mem (⟨i,by omega⟩ : Fin (a+1)) ⟨hu,hgu⟩
      refine ⟨y+u, S.add_mem hy hu', ?_⟩
      rw [← sub_sub, ← he, add_sub_cancel_left]
      exact hv'
  obtain ⟨y,hy,hv⟩ := aux a le_rfl
  have hs' : S ≤ F a := iSup_le fun i => inf_le_left.trans (hf (Nat.le_of_lt_succ i.isLt))
  have hz : x-y ∈ S := Submodule.mem_iSup_of_mem (⟨a,by omega⟩ : Fin (a+1))
    ⟨Submodule.sub_mem _ (h₁ hx) (hs' hy), hv⟩
  exact (S.sub_mem_iff_left hy).mp hz

/-- The diagonal sum of intersection dimensions, just below level k. -/
def diagonalRank (F G : ℕ → Submodule K V) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, finrank K ↥(F i ⊓ G (k-1-i) : Submodule K V)

/-- Consecutive terms of an antidiagonal overlap in the intersection
just below them. The modular law for dimension bounds the rank of the sum. -/
theorem diagonal_step [FiniteDimensional K V] (hf : Monotone F) (hg : Monotone G)
    (a : ℕ) :
    finrank K ↥(⨆ i : Fin (a+1), F i.val ⊓ G (a-i.val)) + diagonalRank F G a ≤
      diagonalRank F G (a+1) := by
  let P (i : ℕ) := F i ⊓ G (a-i)
  let Q (i : ℕ) := F i ⊓ G (a-1-i)
  have h (b : ℕ) :
      finrank K ↥((range (b+1)).sup P) + (∑ i ∈ range b, finrank K ↥(Q i)) ≤
        ∑ i ∈ range (b+1), finrank K ↥(P i) := by
    induction b with
    | zero =>
      have he : (range (0+1)).sup P = P 0 := by simp
      rw [he]
      simp
    | succ b ih =>
      have he : Q b ≤ (range (b+1)).sup P ⊓ P (b+1) := by
        apply le_inf
        · exact (inf_le_inf_left _ (hg (by omega : a-1-b ≤ a-b))).trans
            (Finset.le_sup (f := P) (mem_range.mpr (by omega : b < b+1)))
        · exact inf_le_inf (hf (Nat.le_succ b)) (hg (by omega))
      have hr := Submodule.finrank_mono he
      have hs := Submodule.finrank_sup_add_finrank_inf_eq ((range (b+1)).sup P) (P (b+1))
      rw [sum_range_succ, sum_range_succ (fun i => finrank K ↥(P i)),
        range_add_one, sup_insert, sup_comm]
      omega
  have he : (⨆ i : Fin (a+1), F i.val ⊓ G (a-i.val)) = (range (a+1)).sup P := by
    apply le_antisymm
    · exact iSup_le fun i => Finset.le_sup (f := P) (mem_range.mpr i.isLt)
    · exact Finset.sup_le fun i hi => le_iSup (fun j : Fin (a+1) => P j) ⟨i,mem_range.mp hi⟩
  rw [he]
  exact h a

/-- Summing over the arm indices cancels all interior diagonals. -/
theorem diagonal_sum [FiniteDimensional K V] (hf : Monotone F) (hg : Monotone G)
    (N : ℕ) :
    (∑ a ∈ range N, finrank K ↥(⨆ i : Fin (a+1), F i.val ⊓ G (a-i.val))) ≤
      diagonalRank F G N := by
  induction N with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, add_comm]
    exact (Nat.add_le_add_left ih _).trans (diagonal_step hf hg a)

/-- Once the two filtrations are full at level n, the diagonal of
index 2n has no pair on which both flags are proper. -/
theorem diagonal_end [FiniteDimensional K V] {n : ℕ}
    (hf : ∀ i, n ≤ i → F i = ⊤) (hg : ∀ i, n ≤ i → G i = ⊤) {N : ℕ} (hN : 2*n ≤ N) :
    diagonalRank F G N + N * finrank K V =
      (∑ i ∈ range N, finrank K ↥(F i)) + ∑ i ∈ range N, finrank K ↥(G i) := by
  unfold diagonalRank
  rw [← Finset.sum_range_reflect (fun i => finrank K ↥(G i)) N,
    ← Nat.nsmul_eq_mul, ← Finset.card_range N, ← Finset.sum_const, Finset.card_range,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i < N := mem_range.mp hi
  by_cases h : n ≤ i
  · rw [hf i h, top_inf_eq, finrank_top, add_comm]
  · rw [hg (N-1-i) (by omega), inf_top_eq, finrank_top]

end UnionCorr.StanleySmooth.Honeycomb
end
