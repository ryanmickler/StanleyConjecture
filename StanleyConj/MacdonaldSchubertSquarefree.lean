import StanleyConj.MacdonaldSchubertRaise

/-!
# Squarefree multiplication in the ordered basis

Our *Individual Schubert contributions for a hook input* (23 December
2026, unpublished), "Positions and support", paragraph on moving a
squarefree monomial to the last slots. The maximality argument keeps
track of all input orbits simultaneously.
-/

noncomputable section
open Finset MvPolynomial KnopInterp
namespace SymFun.ColumnSplit.Schubert

variable {n : ℕ}

/-- The second Hecke normalization also preserves orbit zeros. -/
theorem hecke_zero {α : Fin (n+1) → ℕ} {p : Alphabet (n+1)}
    (h : OrbitZero α p) (i : Fin n) : OrbitZero α (hecke macT i p) := by
  rw [hecke_eq_heckeBar_add]
  exact ((orbitZero_heckeBar i).mpr h).add (h.smul _)

/-- The adjacent multiplier is unchanged when neither slot occurs. -/
theorem hecke_mul_away {S : Finset (Fin (n+1))} {i : Fin n}
    (ha : i.castSucc ∉ S) (hb : i.succ ∉ S) (p : Alphabet (n+1)) :
    hecke macT i ((∏ k ∈ S, X k) * p) = (∏ k ∈ S, X k) * hecke macT i p := by
  let s : Alphabet (n+1) := ∏ k ∈ S, X k
  have hs : sw i s = s := by
    unfold s
    rw [sw, map_prod]
    refine prod_congr rfl fun k hk => ?_
    rw [rename_X, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hk ha)
      (ne_of_mem_of_not_mem hk hb)]
  have hd : ddiff i (s*p) = s * ddiff i p := by
    apply ddiff_eq
    rw [mul_left_comm, ddiff_spec, map_mul, hs, mul_sub]
  change hecke macT i (s*p) = s * _
  rw [hecke_apply, hecke_apply, hd, map_mul, hs, mul_sub, mul_smul_comm,
    mul_smul_comm, mul_left_comm s (X i.castSucc)]

/-- If the slot after a selected slot is free, a nonzero test can be
moved one place to the right without introducing any new input orbit. -/
theorem move_right {S : Finset (Fin (n+1))} {i : Fin n}
    (ha : i.castSucc ∉ S) (hb : i.succ ∉ S) {α : Fin (n+1) → ℕ} {p : Alphabet (n+1)}
    (h : ¬ OrbitZero α ((∏ k ∈ insert i.castSucc S, X k) * p)) :
    ¬ OrbitZero α ((∏ k ∈ insert i.succ S, X k) * hecke macT i p) := by
  intro hz
  rw [prod_insert hb, mul_assoc, ← hecke_mul_away ha hb] at hz
  have he := hecke_zero hz i
  have hi (u : Alphabet (n+1)) : heckeBar macT i (hecke macT i u) = macT • u := by
    rw [← hecke_heckeBar macT i u, hecke_eq_heckeBar_add macT i u,
      hecke_eq_heckeBar_add macT i (heckeBar macT i u), map_add, map_smul]
  rw [hecke_X_succ_mul, hi, mul_smul_comm, orbitZero_smul_iff _root_.macT_ne_zero] at he
  rw [prod_insert ha, mul_assoc] at h
  exact h he

/-- A subset with no possible right move is the suffix of its size. -/
theorem eq_tail_of_closed {S : Finset (Fin (n+1))}
    (h : ∀ i : Fin n, i.castSucc ∈ S → i.succ ∈ S) :
    S = tailSlots (n+1) S.card := by
  have hc : S.card ≤ n+1 := by simpa using card_le_univ S
  have ht : tailSlots (n+1) S.card = (slots (n+1) (n+1-S.card))ᶜ := by
    ext i
    simp only [tailSlots, mem_filter, mem_univ, true_and, mem_compl, mem_slots]; omega
  rw [ht]
  refine eq_of_subset_of_card_le ?_ ?_
  · intro i hi
    have hs : Ici i ⊆ S := by
      intro z hz
      have hz' : i.val ≤ z.val := Fin.le_def.mp (show i ≤ z from mem_Ici.mp hz)
      suffices ∀ k, i.val ≤ k → ∀ hk : k < n+1, (⟨k,hk⟩ : Fin (n+1)) ∈ S from
        this z.val hz' z.isLt
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact fun _ => hi
      | succ k _ ih =>
        intro hk'
        exact h ⟨k,by omega⟩ (ih (by omega))
    have hb := card_le_card hs
    rw [Fin.card_Ici] at hb
    rw [mem_compl, mem_slots]; omega
  · rw [card_compl, Fintype.card_fin, show (slots (n+1) (n+1-S.card)).card = n+1-S.card
        from prefix_card (Nat.sub_le _ _)]
    omega

/-- A nonzero output after squarefree multiplication has an input
label whose iterated raise is in that output orbit. -/
theorem squarefree_source {α : Fin (n+1) → ℕ} {p : Alphabet (n+1)}
    (I : Finset (Fin (n+1))) (hn : ¬ OrbitZero α ((∏ i ∈ I, X i) * p)) :
    ∃ β, ¬ OrbitZero β p ∧ InOrbit α (unstar^[I.card] β) := by
  classical
  let W := (univ : Finset (Fin (n+1))).powersetCard I.card
  let A := W.filter (fun S => ∃ g : Alphabet (n+1),
    (∀ β, OrbitZero β p → OrbitZero β g) ∧ ¬ OrbitZero α ((∏ i ∈ S, X i) * g))
  have hi : I ∈ A := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,p,fun _ h => h,hn⟩
  obtain ⟨S,hs,hm⟩ := exists_max_image A (fun S => ∑ i ∈ S, i.val) ⟨I,hi⟩
  obtain ⟨hw,g,hg,hz⟩ := mem_filter.mp hs
  have hc := (mem_powersetCard.mp hw).2
  have he : S = tailSlots (n+1) S.card := by
    apply eq_tail_of_closed
    intro i h
    by_contra h'
    let R := S.erase i.castSucc
    have ha : i.castSucc ∉ R := notMem_erase _ _
    have hb : i.succ ∉ R := fun hh => h' (mem_of_mem_erase hh)
    have hr : insert i.castSucc R = S := insert_erase h
    have hm' := move_right ha hb (α := α) (p := g) (by rwa [hr])
    have ht : insert i.succ R ∈ A := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
        _,fun _ h₀ => hecke_zero (hg _ h₀) i,hm'⟩
      rw [card_insert_of_notMem hb, ← hc, ← hr, card_insert_of_notMem ha]
    have hu := hm _ ht
    rw [sum_insert hb, ← hr, sum_insert ha, Fin.val_succ, Fin.val_castSucc] at hu
    omega
  rw [he, hc] at hz
  obtain ⟨β,hβ,hh⟩ := tail_source (by simpa using card_le_univ I) hz
  exact ⟨β,fun h => hβ (hg _ h),hh⟩

end SymFun.ColumnSplit.Schubert
