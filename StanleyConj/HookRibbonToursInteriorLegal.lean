import StanleyConj.HookRibbonToursInterior

/-!
# A forward exit test allowing a change of label

We extend the argument of `HookRibbonConnectedBounds` and
`HookRibbonConnectedFaces` to a pair of square words without a reference
support. The only input to the mixed bound is that a physical right
letter meets a later physical top letter. This is the exit test used for
the repairs of Lemma 3 in GPT Astra 6.3, *A Boolean interval partition
of the residual circular complex*, unpublished `residual_tour.md`, §3 at
`8709e14`.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Connected Finset Equiv

variable {p a b s i j : ℕ} {c : Bool} {C : Decisions}

/-- For every physical input exiting on the right the complementary
top input of the other grid is physical and later on the line. -/
def Later (p : ℕ) (C : Decisions) : Prop :=
  ∀ {c : Bool} {x y : ℕ}, x < 2*p → y < 2*p → p ≤ x → p ≤ finish p C c x →
    finish p C c x + finish p C (!c) y + 1 = 2*p → x + c.toNat ≤ y

/-- The right suffix above threshold `s` is no larger than the opposite top prefix
above threshold `s+c.toNat`. We express the suffix by its complementary prefix. -/
theorem Later.mixed (h : Later p C)
    (c : Bool) (s : ℕ) (hi : i ≤ p) :
    p-s ≤ countGE (finish p C c) (p+s) (2*p-i) +
      countGE (finish p C (!c)) (p+(s+c.toNat)) i := by
  induction i with
  | zero => rw [Nat.sub_zero, finish_count]; omega
  | succ i ih =>
    have old := ih (by omega)
    let z := 2*p-(i+1)
    have hz : z + i + 1 = 2*p := by unfold z; omega
    rw [show 2*p-i = z+1 by omega, countGE_succ] at old
    rw [countGE_succ]
    have step : p+s ≤ (finish p C c).symm z →
        p+(s+c.toNat) ≤ (finish p C (!c)).symm i := by
      intro hsrc
      have le := h (c := c) (finish_input_lt C c (show z < 2*p by omega))
        (finish_input_lt C (!c) (show i < 2*p by omega))
        (by omega) (by rw [apply_symm_apply]; omega) (by simpa using hz)
      omega
    unfold z at *
    split_ifs at old ⊢ <;> omega

/-- All contacts in a matching pair of square words are allowed triangular sites.
At a forbidden contact the opposite top prefix would have to contain a physical
input strictly beyond its last possible column. -/
theorem Later.triangle (h : Later p C)
    (hi : i < p) (hj : j < p) (hc : C c (p*j+i)) : i + c.toNat ≤ j := by
  have := contact_right hi hj hc
  have := h.mixed c i (show j+1 ≤ p from hj)
  have := top_bound C (!c) (i+c.toNat) (show j+1 ≤ p from hj)
  omega

/-- No decision is lost by restricting to triangular sites when each physical
right exit meets a later top input. -/
theorem Later.contact_sites (h : Later p C)
    (c : Bool) {t : ℕ} (ht : t < p*p) : contactAt (sites p C) c t = C c t := by
  apply Bool.eq_iff_iff.mpr
  rw [contactAt, decide_eq_true_eq]
  constructor
  · rintro ⟨z, hz, rfl, rfl⟩
    exact mem_sites.mp hz
  · intro hc
    have hp : 0 < p := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at ht
    have hi := Nat.mod_lt t hp
    have hj := (Nat.div_lt_iff_lt_mul hp).mpr ht
    have e := Nat.div_add_mod t p
    let z : LSite p := ⟨(c, ⟨_,hi⟩, ⟨_,hj⟩), h.triangle hi hj (by rwa [e])⟩
    have he : z.src.val + p*z.tgt.val = t := (Nat.add_comm _ _).trans e
    exact ⟨z, mem_sites.mpr (by rw [he]; exact hc), rfl, he⟩

/-- For source threshold `s` and upper cut `i`, the outgoing and incoming
rectangular chain lengths satisfy the mixed interval bound. -/
theorem Later.interval (h : Later p C) (c : Bool) (s : ℕ)
    (hi : i ≤ p) :
    height (sites p C) c s i p + height (sites p C) (!c) (s-(!c).toNat) p i ≤ i-s := by
  let t := s-(!c).toNat
  have mixed := h.mixed (!c) t hi
  rw [Bool.not_not] at mixed
  have le₁ := run_le_sorted (C := C) (S := sites p C) (c := c)
    (fun z hz => (h.contact_sites c hz).le) (le_refl _) s i
  have le₂ := run_le_sorted (C := C) (S := sites p C) (c := !c)
    (fun z hz => (h.contact_sites (!c) hz).le) (le_refl _) t (2*p-i)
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
theorem Later.pairOK (h : Later p C)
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
  have := h.interval c l (show u+1 ≤ p from hup)
  omega

/-- A top prefix of length `p` with blanks only among the first
`r` inputs has at least `p-r` physical entries. -/
theorem physical_count {r : ℕ} {σ : Perm ℕ} (h : ∀ x < p, σ x < p → x < r) :
    p ≤ countGE σ p p + r := by
  have aux (k : ℕ) (hk : k ≤ p) : p ≤ countGE σ k p + min k r := by
    induction k with
    | zero => simp [countGE]
    | succ k ih =>
      have le := ih (by omega)
      rw [countGE_drop] at le
      split at le
      next lt => have := h k hk lt; omega
      next => omega
  have := aux p le_rfl
  omega

/-- The rank bound follows from the first-block blanks. -/
theorem Later.rank (h : Later p C) {r : ℕ}
    (bl : ∀ i < p, finish p C c i < p → i < r) :
    chainLenFrom (sites p C) c 0 ≤ r := by
  have le := run_le_sorted (C := C) (S := sites p C) (c := c)
    (fun t ht => (h.contact_sites c ht).le) (le_refl _) 0 p
  have bound := physical_count bl
  have g := top_full (sites p C) c 0
  unfold topGE exits at g
  unfold finish at bound
  simp only [Nat.add_zero,Nat.sub_zero] at g le
  omega

/-- Any pair of square words satisfying the later-input and blank
bounds has a line face as its contact set. -/
theorem Later.face (h : Later p C)
    (bl : ∀ c i, i < p → finish p C c i < p → i < (if c then b else a)) :
    LineFace a b (sites p C) := by
  refine ⟨?_,?_,fun c X hx Y hy => h.pairOK c (mem_powerset.mp hx) (mem_powerset.mp hy)⟩
  · intro X hx cx
    exact (le_longest (mem_powerset.mp hx) cx (fun _ _ => Nat.zero_le _)).trans
      (h.rank (bl false))
  · intro X hx cx
    exact (le_longest (mem_powerset.mp hx) cx (fun _ _ => Nat.zero_le _)).trans
      (h.rank (bl true))

end SymFun.HookRibbon.Circular.Tours
