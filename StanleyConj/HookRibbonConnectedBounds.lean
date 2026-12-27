import StanleyConj.HookRibbonConnectedSweep

/-!
# The mixed bound from fixed pairs of exits

For §3, Lemma 4 of GPT Astra 6.3, *Connectivity for a fixed matching in the hook
degeneration*, unpublished `bdd_circular_subwords.md` at `52e4bc7`, use a witness
support to specify which inputs use each half and which meet across the join. The
comparison of paired physical letters proves the mixed inequalities even for
arbitrary flaggings. This also applies to the perfect matching case of
`residual_tour.md` at `d4c3a3e`, §4, Lemma 5.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Finset Equiv

variable {p a b s i j x y : ℕ} {c : Bool} {S T : Finset (LSite p)} {C : Decisions}

/-- The two square words use the same halves as the reference exits and every pair
of inputs meeting in the new words also meets in the reference words. -/
structure Matches (S : Finset (LSite p)) (C : Decisions) : Prop where
  /-- First-block membership for both colours. -/
  top : ∀ c x, x < 2*p → (finish p C c x < p ↔ exits S c x < p)
  /-- Pairing by complementary positions. -/
  meet : ∀ c x y, x < 2*p → y < 2*p →
    finish p C c x + finish p C (!c) y + 1 = 2*p →
    exits S c x + exits S (!c) y + 1 = 2*p

/-- Each physical right input meets a physical top input later on the alternating
line. Only the existence of a witness support with the given data is needed. -/
theorem Matches.later (h : Matches S C) (hs : S ∈ supports p a b)
    (hx : x < 2*p) (hy : y < 2*p) (hphys : p ≤ x) (hr : p ≤ finish p C c x)
    (he : finish p C c x + finish p C (!c) y + 1 = 2*p) : x + c.toNat ≤ y := by
  have pair := h.meet c x y hx hy he
  have right : p ≤ exits S c x := not_lt.mp (mt (h.top c x hx).mpr hr.not_gt)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hphys
  have hi : i < p := by omega
  have mark := (marked_iff_right S c hi).mpr right
  obtain ⟨⟨u,v⟩, arc, hu⟩ := List.mem_map.mp ((marked_iff_start (mem_supports.mp hs).2 _).mp mark)
  change u = 2*i+c.toNat at hu
  obtain ⟨d,k,l,_,_,hk,hl,eq⟩ := joined_of_label_general hs arc
  have same : d = c ∧ k = i := by cases c <;> cases d <;> simp at hu hk ⊢ <;> omega
  obtain ⟨rfl,rfl⟩ := same
  have e : y = p+l := (exits S (!d)).injective (by omega)
  have lt := ((label_matching S).arc _ arc).1
  cases d <;> simp at hu hl ⊢ <;> omega

/-- For a permutation fixing the complement of the square the full prefix count
is the number of inputs above threshold. -/
theorem finish_count (p : ℕ) (C : Decisions) (c : Bool) (q : ℕ) :
    countGE (finish p C c) q (2*p) = 2*p-q := by
  induction q with
  | zero => simp [countGE]
  | succ q ih =>
    have he : finish p C c q < 2*p ↔ q < 2*p := by
      by_cases h : q < 2*p
      · have hh : finish p C c q < 2*p := by
          by_contra! hn
          have eq := (finish p C c).injective (finish_fixed C c hn)
          omega
        exact iff_of_true hh h
      rw [finish_fixed C c (not_lt.mp h)]
    rw [countGE_drop] at ih
    simp only [he] at ih
    split at ih <;> omega

/-- The right suffix above threshold `s` is no larger than the opposite top prefix
above threshold `s+c.toNat`. We express the suffix by its complementary prefix. -/
theorem Matches.mixed (h : Matches S C) (hs : S ∈ supports p a b)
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
      have le := h.later hs (c := c) (finish_input_lt C c (show z < 2*p by omega))
        (finish_input_lt C (!c) (show i < 2*p by omega))
        (by omega) (by rw [apply_symm_apply]; omega) (by simpa using hz)
      omega
    unfold z at *
    split_ifs at old ⊢ <;> omega

/-- All contacts in a matching pair of square words are allowed triangular sites.
At a forbidden contact the opposite top prefix would have to contain a physical
input strictly beyond its last possible column. -/
theorem Matches.triangle (h : Matches S C) (hs : S ∈ supports p a b)
    (hi : i < p) (hj : j < p) (hc : C c (p*j+i)) : i + c.toNat ≤ j := by
  have := contact_right hi hj hc
  have := h.mixed hs c i (show j+1 ≤ p from hj)
  have := top_bound C (!c) (i+c.toNat) (show j+1 ≤ p from hj)
  omega

/-- The set of triangular contacts in the two square words. -/
def sites (p : ℕ) (C : Decisions) : Finset (LSite p) :=
  univ.filter fun x => C x.col (x.src.val + p*x.tgt.val)

/-- Each actual site is read at its unique colour and forward index. -/
@[simp] theorem mem_sites {z : LSite p} :
    z ∈ sites p C ↔ C z.col (z.src.val + p*z.tgt.val) := by simp [sites]

/-- Reading back the contacts of a site set returns that set. -/
@[simp] theorem sites_contactAt (S : Finset (LSite p)) : sites p (contactAt S) = S := by
  ext z
  rw [mem_sites, contactAt, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, hc, ht⟩
    rwa [← index_inj hc ht]
  · exact fun hz => ⟨z, hz, rfl, rfl⟩

/-- No decision is lost by restricting to triangular sites when the prescribed
halves and pairs agree with a support. -/
theorem Matches.contact_sites (h : Matches S C) (hs : S ∈ supports p a b)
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
    let z : LSite p := ⟨(c, ⟨_,hi⟩, ⟨_,hj⟩), h.triangle hs hi hj (by rwa [e])⟩
    have he : z.src.val + p*z.tgt.val = t := (Nat.add_comm _ _).trans e
    exact ⟨z, mem_sites.mpr (by rw [he]; exact hc), rfl, he⟩

end SymFun.HookRibbon.Circular.Connected
