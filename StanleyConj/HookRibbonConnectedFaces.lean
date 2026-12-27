import StanleyConj.HookRibbonConnectedBounds

/-!
# From matched square words to line faces

The converse in GPT Astra 6.3, *Connectivity for a fixed matching in the hook
degeneration*, unpublished `bdd_circular_subwords.md` at `52e4bc7`, §3, Lemma 4.
We use the comparison with decreasing sort in only one direction. Thus the face
test holds without reducedness, and the size bound forces minimum length for the
words coming from a largest support. The same argument applies to
`residual_tour.md` at `d4c3a3e`, §4, Lemma 5.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Finset Equiv

variable {p a b s i : ℕ} {c : Bool} {S T : Finset (LSite p)} {C : Decisions}

/-- Same membership in a prefix determines its count above every input threshold. -/
theorem count_of_membership {σ τ : Perm ℕ} (h : ∀ x < s, σ x < i ↔ τ x < i) :
    countGE σ s i = countGE τ s i := by
  induction s with
  | zero => simp [countGE]
  | succ s ih =>
    have he := ih (fun x hx => h x (by omega))
    rw [countGE_drop, countGE_drop τ] at he
    simp only [h s (by omega)] at he
    exact Nat.add_right_cancel he

/-- Matching block membership bounds the attained rank of each contact set by
the corresponding rank of the witness. -/
theorem Matches.rank (h : Matches S C) (hs : S ∈ supports p a b) (c : Bool) :
    chainLenFrom (sites p C) c 0 ≤ chainLenFrom S c 0 := by
  have le := run_le_sorted (C := C) (S := sites p C) (c := c)
    (fun t ht => (h.contact_sites hs c ht).le) (le_refl _) 0 p
  have eq : countGE (finish p C c) p p = countGE (exits S c) p p :=
    count_of_membership fun x hx => h.top c x (by omega)
  have f := top_full S c 0
  have g := top_full (sites p C) c 0
  unfold topGE exits at f g
  unfold finish exits at eq
  simp only [Nat.add_zero, Nat.sub_zero] at f g le
  omega

/-- For source threshold `s` and upper cut `i`, the outgoing and incoming
rectangular chain lengths satisfy the mixed interval bound. -/
theorem Matches.interval (h : Matches S C) (hs : S ∈ supports p a b) (c : Bool) (s : ℕ)
    (hi : i ≤ p) :
    height (sites p C) c s i p + height (sites p C) (!c) (s-(!c).toNat) p i ≤ i-s := by
  let t := s-(!c).toNat
  have mixed := h.mixed hs (!c) t hi
  rw [Bool.not_not] at mixed
  have le₁ := run_le_sorted (C := C) (S := sites p C) (c := c)
    (fun z hz => (h.contact_sites hs c hz).le) (le_refl _) s i
  have le₂ := run_le_sorted (C := C) (S := sites p C) (c := !c)
    (fun z hz => (h.contact_sites hs (!c) hz).le) (le_refl _) t (2*p-i)
  have e₁ := top_count (sites p C) c s hi
  have e₂ := right_count (sites p C) (!c) t hi
  have lower : countGE (finish p C c) (p+(t+(!c).toNat)) i ≤ countGE (finish p C c) (p+s) i := by
    by_cases he : t + (!c).toNat = s
    · rw [he]
    · have hn : p+(t+(!c).toNat) = p+s+1 := by
        cases c <;> simp [t] at he ⊢
        omega
      rw [hn, countGE_drop _ (p+s)]
      omega
  unfold finish at lower mixed
  change _ + height _ _ t _ _ ≤ _
  omega

/-- The rectangular inequalities imply the original pair test by taking the
smallest source threshold and largest terminal index in its definition. -/
theorem Matches.pairOK (h : Matches S C) (hs : S ∈ supports p a b)
    (c : Bool) {X Y : Finset (LSite p)} (hx : X ⊆ sites p C) (hy : Y ⊆ sites p C) :
    PairOK c X Y := by
  intro cx cy nx _ bad
  let lo := X.image (fun z => z.src.val) ∪ Y.image (fun z => z.src.val + if c then 0 else 1)
  let hi := X.image (fun z => z.src.val) ∪ Y.image (fun z => z.tgt.val)
  obtain ⟨z,hz⟩ := nx
  have h₀ : z.src.val ∈ lo := mem_union_left _ (mem_image_of_mem _ hz)
  have h₁ : z.src.val ∈ hi := mem_union_left _ (mem_image_of_mem _ hz)
  obtain ⟨l,hl,low⟩ := exists_min_image lo id ⟨_, h₀⟩
  obtain ⟨u,hu,up⟩ := exists_max_image hi id ⟨_, h₁⟩
  simp only [id_eq] at low up
  have hup : u < p := by
    rcases mem_union.mp hu with hu | hu <;> obtain ⟨w,_,rfl⟩ := mem_image.mp hu
    · exact w.src.isLt
    · exact w.tgt.isLt
  have bx : Rect (sites p C) c l (u+1) p X :=
    ⟨hx, cx, fun w hw => low _ (mem_union_left _ (mem_image_of_mem _ hw)),
      fun w hw => Nat.lt_succ_of_le (up _ (mem_union_left _ (mem_image_of_mem _ hw))),
      fun w _ => w.tgt.isLt⟩
  have by' : Rect (sites p C) (!c) (l-(!c).toNat) p (u+1) Y := by
    refine ⟨hy, cy, ?_, fun w _ => w.src.isLt, fun w hw =>
      Nat.lt_succ_of_le (up _ (mem_union_right _ (mem_image_of_mem _ hw)))⟩
    intro w hw
    have le := low (w.src.val + if c then 0 else 1) (mem_union_right _ (mem_image_of_mem _ hw))
    cases c <;> simp at le ⊢ <;> omega
  have non := low _ h₀
  have bound := up _ h₁
  have := bad l hl u hu
  have := bx.le
  have := by'.le
  have := h.interval hs c l (show u+1 ≤ p from hup)
  omega

/-- All contact sets with the same paired inputs and halves as a witness support
are line faces. This statement does not require reducedness of the words. -/
theorem Matches.face (h : Matches S C) (hs : S ∈ supports p a b) :
    LineFace a b (sites p C) := by
  have rank (c : Bool) : chainLenFrom S c 0 ≤ if c then b else a := by
    obtain ⟨T, sub, chain, _, eq⟩ := longest S c 0
    rw [← eq]
    cases c
    · exact (mem_supports.mp hs).2.1 _ (mem_powerset.mpr sub) chain
    · exact (mem_supports.mp hs).2.2.1 _ (mem_powerset.mpr sub) chain
  refine ⟨?_, ?_, fun c X hx Y hy => h.pairOK hs c (mem_powerset.mp hx) (mem_powerset.mp hy)⟩
  · intro X hx cx
    exact (le_longest (mem_powerset.mp hx) cx (fun _ _ => Nat.zero_le _)).trans
      ((h.rank hs false).trans (rank false))
  · intro X hx cx
    exact (le_longest (mem_powerset.mp hx) cx (fun _ _ => Nat.zero_le _)).trans
      ((h.rank hs true).trans (rank true))

/-- No matching pair of flaggings can have more contacts than the witness. -/
theorem Matches.card_le (h : Matches S C) (hs : S ∈ supports p a b) :
    (sites p C).card ≤ S.card := by
  have := size_bound (h.face hs)
  have := h.rank hs false
  have := (support_equality_general hs).1
  have := (mem_supports.mp hs).1
  omega

end SymFun.HookRibbon.Circular.Connected
