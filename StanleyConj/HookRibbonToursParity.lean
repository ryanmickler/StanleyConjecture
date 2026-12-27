import StanleyConj.HookRibbonToursConnections

/-!
# Parity of the traversal on slots

For the traversal of GPT Astra 6.3, `mixed_hook_tours.md`, §3 at `6a9e64d`
(unpublished), we give a permutation argument. Every contact removes
one transposition from the full grid word. The facet cardinality then
forces the permutation on slots to have negative sign, independently
of the grid exits.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Equiv.Perm

variable {p a b : ℕ}

/-- The contacts read before a time on a prescribed line. -/
def past (F : Finset (Site p)) (s : Bool) (t : ℕ) :=
  F.filter fun x => side x = s ∧ time (localSite x) < t

/-- At a crossing the set of contacts already read does not change. -/
theorem past_crossing {F : Finset (Site p)} {s : Bool} {t : ℕ}
    (h : ∀ x ∈ F, siteAt p s t ≠ some x) : past F s (t+1) = past F s t := by
  ext x
  simp only [past,mem_filter]
  constructor
  · rintro ⟨hx,hs,ht⟩
    refine ⟨hx,hs,lt_of_le_of_ne (Nat.le_of_lt_succ ht) ?_⟩
    intro e
    exact h x hx (by rw [← hs, ← e, siteAt_time])
  · rintro ⟨hx,hs,ht⟩
    exact ⟨hx,hs,Nat.lt_succ_of_lt ht⟩

/-- Exactly one new site is counted at a contact. -/
theorem past_contact {F : Finset (Site p)} {s : Bool} {t : ℕ} {x : Site p}
    (hx : x ∈ F) (h : siteAt p s t = some x) :
    (past F s (t+1)).card = (past F s t).card + 1 := by
  obtain ⟨hs,ht⟩ := of_siteAt h
  have e : past F s (t+1) = insert x (past F s t) := by
    ext y
    simp only [past,mem_filter,mem_insert]
    constructor
    · rintro ⟨hy,hys,hyt⟩
      rcases (Nat.le_of_lt_succ hyt).eq_or_lt with eq | lt
      · left
        exact Option.some.inj ((siteAt_time y).symm.trans (by rw [hys,eq,h]))
      · exact .inr ⟨hy,hys,lt⟩
    · rintro (rfl | ⟨hy,hys,hyt⟩)
      · exact ⟨hx,hs,by omega⟩
      · exact ⟨hy,hys,by omega⟩
  rw [e, card_insert_of_notMem (by simp [past,ht])]

/-- Realize a single compulsory crossing on slots with the other line fixed. -/
theorem crossing_perm (s : Bool) (k : ℕ) (hk : k+1 < 2*p) :
    ∃ σ : Perm (Slot p), sign σ = -1 ∧ ∀ z,
      readSlot (σ z) = ((readSlot z).1, if (readSlot z).1 = s then
        Equiv.swap k (k+1) (readSlot z).2 else (readSlot z).2) := by
  obtain ⟨x,hx⟩ := exists_read s (show k < 2*p by omega)
  obtain ⟨y,hy⟩ := exists_read s hk
  have ne : x ≠ y := by rintro rfl; simp [hx] at hy
  refine ⟨Equiv.swap x y,sign_swap ne,?_⟩
  intro z
  rw [read_injective.map_swap, hx, hy]
  obtain ⟨u,i⟩ := readSlot z
  simp [Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- The permutation of one line through time `t`. Counting a factor of
`-1` for every contact restores the sign of the unmodified word. -/
theorem position_perm (F : Finset (Site p)) (s : Bool) {t : ℕ} (ht : t ≤ length p) :
    ∃ σ : Perm (Slot p), sign σ * (-1)^(past F s t).card = (-1)^t ∧ ∀ z,
      readSlot (σ z) = ((readSlot z).1, if (readSlot z).1 = s then
        pos F s t (readSlot z).2 else (readSlot z).2) := by
  induction t with
  | zero => exact ⟨1,by simp [past],by simp [pos]⟩
  | succ t ih =>
    obtain ⟨σ,sg,hs⟩ := ih (by omega)
    by_cases contact : ∃ x ∈ F, siteAt p s t = some x
    · obtain ⟨x,hx,h⟩ := contact
      refine ⟨σ,?_,?_⟩
      · rw [past_contact hx h,pow_succ,← mul_assoc,sg,pow_succ]
      · intro z
        simpa [pos,move,h,hx] using hs z
    · have cross : ∀ x ∈ F, siteAt p s t ≠ some x := by simpa using contact
      have m : move F s t = Equiv.swap (lower p t) (lower p t + 1) := by
        simp only [move]
        split
        next x h =>
          rw [ite_eq_right (show x ∉ F from fun hx => cross x hx h)]
        next => rfl
      obtain ⟨τ,st,he⟩ := crossing_perm s _ (lower_bound ht)
      refine ⟨τ * σ,?_,?_⟩
      · rw [past_crossing cross,map_mul,st,mul_assoc,sg,pow_succ,mul_comm]
      · intro z
        rw [mul_apply,he,hs]
        by_cases h : (readSlot z).1 = s <;> simp [pos,m,h]

/-- Both joined grids together have sign `(-1)^|F|`. -/
theorem joined_perm (F : Finset (Site p)) :
    ∃ σ : Perm (Slot p), sign σ = (-1)^F.card ∧ ∀ z,
      readSlot (σ z) = ((readSlot z).1, pos F (readSlot z).1 (length p) (readSlot z).2) := by
  obtain ⟨σ,hs,es⟩ := position_perm F false (le_refl _)
  obtain ⟨τ,ht,et⟩ := position_perm F true (le_refl _)
  have cnt : (past F false (length p)).card + (past F true (length p)).card = F.card := by
    simpa [past,time_lt] using card_filter_add_card_filter_not (s := F)
      (fun x => side x = false)
  refine ⟨σ * τ,?_,?_⟩
  · have h : sign (σ * τ) * (-1)^F.card = 1 := by
      rw [map_mul,← cnt,pow_add,mul_mul_mul_comm,hs,ht,← pow_add,← two_mul,pow_mul]
      simp
    have e : ((-1 : ℤˣ)^F.card) * (-1)^F.card = 1 := by
      rw [← pow_add,← two_mul,pow_mul]
      simp
    exact mul_right_cancel (h.trans e.symm)
  · intro z
    rw [mul_apply,es,et]
    cases h : (readSlot z).1 <;> simp

/-- **Every ordinary facet gives an odd permutation on slots**, with no
assumptions on the matching or any individual exits. -/
theorem odd_slot_perm {F : Finset (Site (a+b+1))} (hf : F ∈ circularFacets a b) :
    ∃ σ : Perm (Slot (a+b+1)), sign σ = -1 ∧ ∀ z,
      readSlot (σ z) = nextSlot a b F (readSlot z) := by
  obtain ⟨σ,hs,es⟩ := joined_perm F
  refine ⟨connection a b * σ,?_,?_⟩
  · rw [map_mul,sign_connection,hs,← pow_add,card_facet hf]
    have h := two_mul_choose_two_add (a+b+1)
    have e : a+b+1 + ((a+b+1)^2 - 1) = 2*((a+b+1).choose 2 + (a+b))+1 := by
      rw [sq]
      omega
    rw [e,pow_succ,pow_mul]
    simp
  · intro z
    rw [mul_apply,read_connection,es]
    rfl

end SymFun.HookRibbon.Circular.Tours
