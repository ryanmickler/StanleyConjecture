import StanleyConj.HookRibbonCircular

/-!
# Suffix bounds for marked columns

We prove the chain inequalities used in the stack argument of
`bdd_circular_facets.md`, §3, Lemma 4 (Codex's notes at `52e4bc7`,
unpublished). We count marks remaining after each cut of the alternating
line. At a cut just after an X position the two source thresholds differ
by one. The strict triangle is essential for the resulting bound.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p a b : ℕ} {S C : Finset (LSite p)} {t : Bool} {i : ℕ}

/-- Restriction to a subset preserves the chain conditions. -/
theorem subchain {D : Finset (LSite p)} (hc : IsChain t C) (hd : D ⊆ C) :
    IsChain t D :=
  ⟨fun x hx => hc.1 x (hd hx),
   fun x hx y hy => hc.2.1 x (hd hx) y (hd hy),
   fun x hx y hy => hc.2.2 x (hd hx) y (hd hy)⟩

/-- A chain attaining the suffix maximum exists even if it is empty. -/
theorem longest (S : Finset (LSite p)) (t : Bool) (i : ℕ) :
    ∃ C ⊆ S, IsChain t C ∧ (∀ x ∈ C, i ≤ x.src.val) ∧ C.card = chainLenFrom S t i := by
  unfold chainLenFrom
  obtain ⟨C,h,e⟩ := exists_mem_eq_sup
    (((S.filter fun s => s.col = t ∧ i ≤ s.src.val).powerset).filter (IsChain t))
    ⟨∅, by simp [IsChain]⟩ card
  obtain ⟨hs,hc⟩ := mem_filter.mp h
  have hsub := mem_powerset.mp hs
  exact ⟨C,hsub.trans (filter_subset _ _),hc,fun _ hx => (mem_filter.mp (hsub hx)).2.2,e.symm⟩

/-- A chain supported in the suffix is bounded by the suffix maximum. -/
theorem le_longest (hs : C ⊆ S) (hc : IsChain t C) (hi : ∀ x ∈ C, i ≤ x.src.val) :
    C.card ≤ chainLenFrom S t i :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr
    (fun x hx => mem_filter.mpr ⟨hs hx,hc.1 x hx,hi x hx⟩), hc⟩)

/-- A source column contributes at most one to the suffix maximum. -/
theorem chainLen_step (S : Finset (LSite p)) (t : Bool) (i : ℕ) :
    chainLenFrom S t (i+1) ≤ chainLenFrom S t i ∧
    chainLenFrom S t i ≤ chainLenFrom S t (i+1) + 1 := by
  constructor
  · obtain ⟨C,hs,hc,hi,e⟩ := longest S t (i+1)
    rw [← e]
    exact le_longest hs hc (fun x hx => Nat.le_of_succ_le (hi x hx))
  obtain ⟨C,hs,hc,hi,e⟩ := longest S t i
  rw [← e]
  by_cases h : ∃ x ∈ C, x.src.val = i
  · obtain ⟨x,hx,ex⟩ := h
    have sub := erase_subset x C
    have hl : (C.erase x).card ≤ chainLenFrom S t (i+1) := by
      apply le_longest (sub.trans hs) (subchain hc sub)
      intro y hy
      obtain ⟨ne,hy⟩ := mem_erase.mp hy
      have hne : y.src.val ≠ x.src.val := fun e => ne (hc.2.1 y hy x hx (Fin.ext e))
      have := hi y hy
      omega
    have := card_erase_add_one hx
    omega
  · refine Nat.le_succ_of_le (le_longest hs hc ?_)
    intro x hx
    have := hi x hx
    have hn : x.src.val ≠ i := fun e => h ⟨x,hx,e⟩
    omega

/-- A chain in a suffix has at most one site per allowed source. There is
no site in the last source column of the strict triangle. -/
theorem chainLen_width (S : Finset (LSite p)) (t : Bool) (i : ℕ) :
    chainLenFrom S t i ≤ p - t.toNat - i := by
  obtain ⟨C,-,hc,hi,e⟩ := longest S t i
  rw [← e, ← Nat.card_Ico]
  apply card_le_card_of_injOn (fun x => x.src.val)
  · intro x hx
    apply mem_Ico.mpr
    have h := x.2
    change x.src.val + x.col.toNat ≤ x.tgt.val at h
    rw [hc.1 x hx] at h
    exact ⟨hi x hx,by change x.src.val < p - t.toNat; omega⟩
  · exact fun x hx y hy he => hc.2.1 x hx y hy (Fin.ext he)

/-- The two suffix maxima of a line face satisfy the mixed bound at
right endpoint `p`. The earlier source threshold for the other colour
accounts for the strict triangle. -/
theorem mixed_suffix (h : LineFace a b S) (t : Bool) (i : ℕ) :
    chainLenFrom S t (i + (!t).toNat) + chainLenFrom S (!t) i ≤ p - (i + (!t).toNat) := by
  obtain ⟨C,hs,hc,hi,ec⟩ := longest S t (i + (!t).toNat)
  obtain ⟨D,hs',hd,hi',ed⟩ := longest S (!t) i
  by_cases hn : C.Nonempty
  · by_cases hn' : D.Nonempty
    · by_contra! bad
      apply h.2.2 t C (mem_powerset.mpr hs) D (mem_powerset.mpr hs') hc hd hn hn'
      intro l hl u hu
      have low : i + (!t).toNat ≤ l := by
        rcases mem_union.mp hl with h | h
        · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
          exact hi x hx
        · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
          have := hi' x hx
          cases t <;> simp <;> omega
      have high : u < p := by
        rcases mem_union.mp hu with h | h <;>
          obtain ⟨x,_,rfl⟩ := mem_image.mp h
        · exact x.src.isLt
        · exact x.tgt.isLt
      omega
    · have := chainLen_width S t (i + (!t).toNat)
      rw [not_nonempty_iff_eq_empty.mp hn', card_empty] at ed
      omega
  · have := chainLen_width S (!t) i
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty] at ec
    omega

/-- At a physical position of colour `t` the mark test is exactly a drop
of one in the corresponding suffix length. -/
theorem marked_iff_drop (S : Finset (LSite p)) (t : Bool) {i : ℕ} (hi : i < p) :
    2*i+t.toNat ∈ marked S ↔ chainLenFrom S t (i+1) < chainLenFrom S t i := by
  constructor
  · intro h
    obtain ⟨⟨c,j⟩,hj,he⟩ := mem_image.mp h
    change 2*j.val+c.toNat = 2*i+t.toNat at he
    have e : c = t ∧ j.val = i := by cases c <;> cases t <;> simp at he ⊢ <;> omega
    obtain ⟨rfl,rfl⟩ := e
    exact (mem_filter.mp hj).2
  · intro h
    exact mem_image.mpr ⟨(t,⟨i,hi⟩),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

/-- The sum of the two suffix lengths after reading `n` positions. -/
def remaining (S : Finset (LSite p)) (n : ℕ) : ℕ :=
  chainLenFrom S false ((n+1)/2) + chainLenFrom S true (n/2)

/-- The sum decreases by one exactly at a mark. -/
theorem remaining_step (S : Finset (LSite p)) {n : ℕ} (hn : n < 2*p) :
    remaining S n = remaining S (n+1) + if n ∈ marked S then 1 else 0 := by
  have hi : n/2 < p := by omega
  unfold remaining
  by_cases h : n % 2 = 0
  · have hm := marked_iff_drop S false hi
    rw [show 2*(n/2)+false.toNat = n by simp; omega] at hm
    rw [show (n+1)/2 = n/2 by omega, show (n+1+1)/2 = n/2+1 by omega]
    have := chainLen_step S false (n/2)
    simp only [hm]
    split <;> omega
  · have hm := marked_iff_drop S true hi
    rw [show 2*(n/2)+true.toNat = n by simp; omega] at hm
    rw [show (n+1)/2 = n/2+1 by omega, show (n+1+1)/2 = n/2+1 by omega]
    have := chainLen_step S true (n/2)
    simp only [hm]
    split <;> omega

/-- In a line face, at most half of any suffix consists of marks. -/
theorem remaining_bound (h : LineFace a b S) {n : ℕ} (hn : n ≤ 2*p) :
    2 * remaining S n + n ≤ 2*p := by
  unfold remaining
  by_cases he : n % 2 = 0
  · have := mixed_suffix h true (n/2)
    simp only [Bool.not_true, Bool.toNat_false, Nat.add_zero] at this
    rw [show (n+1)/2 = n/2 by omega]
    omega
  · have := mixed_suffix h false (n/2)
    simp only [Bool.not_false, Bool.toNat_true] at this
    rw [show (n+1)/2 = n/2+1 by omega]
    omega

end SymFun.HookRibbon.Circular.Tours
