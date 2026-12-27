import StanleyConj.HookRibbonConnectedFaces

/-!
# Largest supports with prescribed halves and paired inputs

GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*,
`bdd_circular_subwords.md` at `52e4bc7`, §3, Lemma 4, and *A Boolean interval partition of the
residual circular complex*, `residual_tour.md` at `d4c3a3e`, §4, Lemma 5 (both unpublished). We use
the general exit tests in `HookRibbonToursCircuits`, so both rank sums are covered. The argument
specifying the last exit follows `Tours.exitPos_eq_of_label` with the general tests.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Finset Equiv

variable {p a b i : ℕ} {S T : Finset (LSite p)} {C : Decisions}

/-- For a largest support the two square words give its sorting exits. -/
theorem finish_support (hs : S ∈ supports p a b) (c : Bool) :
    finish p (contactAt S) c = exits S c := by
  rw [finish, run_contactAt, (support_equality_general hs).2.2.1]

/-- Agreement of all contact decisions on the square implies agreement of exits. -/
theorem finish_congr {C' : Decisions} (h : ∀ c t, t < p*p → C c t = C' c t) (c : Bool) :
    finish p C c = finish p C' c := by
  suffices ∀ n ≤ p*p, run p C c n = run p C' c n from this _ le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih => rw [run, run, h c n hn, ih (by omega)]

/-- If a physical path ends at a blank, this blank is forced by the first rank
alone, including when the sum of the two rank bounds is `p`. -/
theorem physical_blank (hs : S ∈ supports p a b) (hi : i < p)
    (hb : p ≤ exitPos S (p+i)) : exitPos S (p+i) = p+a := by
  have bound : exitPos S (p+i) < 2*p := pos_lt _ _ le_rfl (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hb
  by_cases he : j = a
  · omega
  have h := fixed_blank_exits_general hs (show j < p by omega) he
  have := (exitPos S).injective (hj.trans h.symm)
  omega

/-- The physical arc test and fixed blank paths determine the entire joined
permutation from the label, even if there is no exposed physical letter. -/
theorem joined_eq (hs : S ∈ supports p a b) (ht : T ∈ supports p a b)
    (lab : label S = label T) : exitPos S = exitPos T := by
  have rest (x : ℕ) (ne : x ≠ a) : exitPos S x = exitPos T x := by
    by_cases lo : x < p
    · rw [fixed_blank_exits_general hs lo ne, fixed_blank_exits_general ht lo ne]
    by_cases hi : 2*p ≤ x
    · rw [exitPos_fixed _ hi, exitPos_fixed _ hi]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lo)
    have lt : i < p := by omega
    have e (j : ℕ) (hj : j < p) : exitPos S (p+i) = j ↔ exitPos T (p+i) = j := by
      rw [exitPos_iff_arcAt_general hs lt hj, exitPos_iff_arcAt_general ht lt hj, lab]
    by_cases h : exitPos S (p+i) < p
    · exact ((e _ h).mp rfl).symm
    by_cases h' : exitPos T (p+i) < p
    · exact (e _ h').mpr rfl
    rw [physical_blank hs lt (not_lt.mp h), physical_blank ht lt (not_lt.mp h')]
  ext x
  by_cases ne : x ≠ a
  · exact rest _ ne
  obtain ⟨y,hy⟩ := (exitPos T).surjective (exitPos S x)
  by_cases ey : y = a
  · rw [show y = x by omega] at hy
    exact hy.symm
  have := (exitPos S).injective ((rest _ ey).trans hy)
  omega

/-- A blank is in the first block exactly when its index is below the attained rank. -/
theorem blank_top_iff (S : Finset (LSite p)) (c : Bool) (hi : i < p) :
    exits S c i < p ↔ i < chainLenFrom S c 0 := by
  refine ⟨fun ht => ?_, blank_top hi⟩
  have he := blank_position S c hi
  have hf := top_full S c 0
  simp only [topGE, Nat.add_zero, Nat.sub_zero] at hf
  have hl := countGE_lipschitz (exits S c) p (show exits S c i+1 ≤ p from ht)
  rw [countGE_succ, symm_apply_apply, ite_eq_right hi.not_ge] at hl
  omega

/-- Equal labels fix the membership of every input in the first exit block.
For physical inputs this reads off marks. For blanks use the rank, counted by
the same marks. -/
theorem top_iff (hs : S ∈ supports p a b) (ht : T ∈ supports p a b)
    (lab : label S = label T) (c : Bool) (hi : i < 2*p) :
    exits S c i < p ↔ exits T c i < p := by
  have hm : marked S = marked T := by
    ext x
    rw [marked_iff_start (mem_supports.mp hs).2, marked_iff_start (mem_supports.mp ht).2, lab]
  by_cases h : i < p
  · have rank (k : ℕ) (hk : k ≤ p) : chainLenFrom S c k = chainLenFrom T c k := by
      induction hk using Nat.decreasingInduction with
      | self => have := chainLen_width S c p; have := chainLen_width T c p; omega
      | of_succ k hk ih =>
        have drop := (marked_iff_drop S c hk).symm
        rw [hm, marked_iff_drop T c hk] at drop
        have := chainLen_step S c k
        have := chainLen_step T c k
        omega
    rw [blank_top_iff _ _ h, blank_top_iff _ _ h, rank _ (Nat.zero_le p)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  have hj : j < p := by omega
  rw [← not_le, ← not_le, ← marked_iff_right S c hj, ← marked_iff_right T c hj, hm]

/-- Every largest support with the reference label realizes the prescribed
pairing and the two prescribed halves. -/
theorem matches_of_label (hs : S ∈ supports p a b) (ht : T ∈ supports p a b)
    (lab : label T = label S) : Matches S (contactAt T) := by
  refine ⟨fun c x hx => by rw [finish_support ht]; exact top_iff ht hs lab c hx, ?_⟩
  have pair (x y : ℕ) (hx : x < 2*p) :
      finish p (contactAt T) false x + finish p (contactAt T) true y + 1 = 2*p →
      exits S false x + exits S true y + 1 = 2*p := by
    simp only [finish, run_contactAt, ← (support_equality_general hs).2.2.1]
    rw [← join_iff T hx, ← join_iff S hx]
    change exitPos T x + y + 1 = 2*p → exitPos S x + y + 1 = 2*p
    rw [joined_eq ht hs lab]
    exact id
  intro c x y hx hy he
  cases c
  · exact pair x y hx he
  · rw [Nat.add_comm (finish _ _ true x)] at he
    rw [Nat.add_comm (exits _ true x)]
    exact pair y x hy he

/-- At the maximum size, the recovered site set is a support of the original
label. This uses only the prescribed membership for the final label test. -/
theorem Matches.support_label (h : Matches S C) (hs : S ∈ supports p a b)
    (hcard : (sites p C).card = S.card) :
    sites p C ∈ supports p a b ∧ label (sites p C) = label S := by
  have ht := mem_supports.mpr ⟨hcard.trans (mem_supports.mp hs).1, h.face hs⟩
  have hm : marked (sites p C) = marked S := by
    have e (c : Bool) (i : ℕ) (hi : i < p) :
        2*i+c.toNat ∈ marked (sites p C) ↔ 2*i+c.toNat ∈ marked S := by
      rw [marked_iff_right _ _ hi, marked_iff_right _ _ hi, ← finish_support ht,
        finish_congr (h.contact_sites hs), ← not_lt, ← not_lt, h.top c _ (by omega)]
    ext x
    by_cases hx : x < 2*p
    · rcases Nat.mod_two_eq_zero_or_one x with he | he
      · simpa [show 2*(x/2) = x by omega] using e false (x/2) (by omega)
      · simpa [show 2*(x/2)+1 = x by omega] using e true (x/2) (by omega)
    · have outside (R : Finset (LSite p)) : x ∉ marked R := by
        intro hh
        obtain ⟨⟨c,i⟩,_,rfl⟩ := mem_image.mp hh
        cases c <;> simp at hx
        omega
      exact iff_of_false (outside _) (outside _)
  exact ⟨ht, by unfold label; rw [hm]⟩

end SymFun.HookRibbon.Circular.Connected
