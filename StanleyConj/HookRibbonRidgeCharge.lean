import StanleyConj.HookRibbonToursInterior
import StanleyConj.HookRibbonToursInteriorRepairs

/-!
# Charges at ordinary circular ridges

Codex, *The ridge count for circular complexes*, unpublished
`bdd_circular_ridges.md` at `52e4bc7`, §§5–6, Lemmas 5 and 6. A path has
the weight of its input in the joined word. The first blank has index
zero. On the opposite line the local ranks are interchanged. We apply
the same-label exchange criterion to a contact next to a fixed blank.
The adjacent fixed blank bounds the other path all the way to the
appropriate end of the word.
-/

namespace SymFun.HookRibbon.Circular.Tours.Ridge

open Finset Equiv

variable {p a b i j k t u : ℕ} {F G : Finset (Site p)} {s : Bool} {x y : Site p}

/-- With local rank `a`, the blank of index `a` and the physical inputs
have weight zero. The other blanks have weight `a-i` in joined order. -/
def weight (p a i : ℕ) : ℤ := if i < p then (a : ℤ) - i else 0

/-- Charge of a comparison with local first rank `a`. -/
def localCharge (a : ℕ) (F : Finset (Site p)) (x : Site p) : ℤ :=
  weight p a (entry F x false) - weight p a (entry F x true)

/-- Charge on the two lines in the original rank convention. -/
def charge (a b : ℕ) (F : Finset (Site p)) (x : Site p) : ℤ :=
  localCharge (if side x then b else a) F x

/-- Once a path lies to the left of a fixed blank it stays on that
side. The blank is monotone and the other path can move at most one
step, with equality of positions excluded by injectivity. -/
theorem left_of_fixed (hf : lineSupport F s ∈ supports p a b) (hk : k < p) (ka : k ≠ a)
    (ht : t ≤ u) (hu : u ≤ length p) (h : pos F s t i < pos F s t k) :
    pos F s u i < pos F s u k := by
  induction u, ht using Nat.le_induction with
  | base => exact h
  | succ u _ ih =>
    have ne := (pos F s (u+1)).injective.ne (show i ≠ k from fun e => h.ne (congrArg _ e))
    have := (pos_step_bounds F s u i).2
    have := fixed_monotone hf hk ka hu
    have prev := ih (by omega)
    omega

/-- A path to the right of a fixed blank was to its right at every
earlier time. -/
theorem right_of_fixed (hf : lineSupport F s ∈ supports p a b) (hk : k < p) (ka : k ≠ a)
    (ht : t ≤ u) (hu : u ≤ length p) (h : pos F s u k < pos F s u j) :
    pos F s t k < pos F s t j := by
  have ne : k ≠ j := fun e => h.ne (congrArg _ e)
  exact ((pos F s t).injective.ne ne).lt_or_gt.resolve_right fun l =>
    h.asymm (left_of_fixed hf hk ka ht hu l)

/-- Blank inputs are strictly ordered at any time in the first square. -/
theorem first_blanks (hf : lineSupport F s ∈ supports p a b)
    (ht : t ≤ p*p) (ij : i < j) (pj : j < p) : pos F s t i < pos F s t j := by
  rw [pos_support,forward_first _ ht,forward_prefix_general hf _ ht]
  exact sorted_blanks _ _ _ ij pj

/-- At any time in the second square the paths exiting at blanks are
ordered by their terminal positions, including the extra blank. -/
theorem last_blanks (hf : lineSupport F s ∈ supports p a b)
    (ht : p*p ≤ t) (ht' : t ≤ length p)
    (lo : p ≤ pos F s (length p) i)
    (ij : pos F s (length p) i < pos F s (length p) j)
    (hi : pos F s (length p) j < 2*p) : pos F s t i < pos F s t j := by
  let v := length p - t
  have hv : v ≤ p*p := by unfold v length; omega
  have ref (z : ℕ) (hz : pos F s (length p) z < 2*p) :
      pos F s t z + sorted (lineSupport F s) true v (2*p-1-pos F s (length p) z) + 1 = 2*p := by
    rw [pos_support] at hz ⊢
    rw [pos_support F s (length p)]
    have e := forward_second (lineSupport F s) z
      (2*p-1-pos ((lineSupport F s).disjSum (lineSupport F s)) false (length p) z)
      (by omega) hv
    rw [show length p - v = t by unfold v; omega,forward_prefix_general hf _ hv] at e
    exact e
  have ord := sorted_blanks (lineSupport F s) true v
    (show 2*p-1-pos F s (length p) j < 2*p-1-pos F s (length p) i by omega) (by omega)
  have := ref i (ij.trans hi)
  have := ref j hi
  omega

/-- A contact of an early and a late fixed path is impossible.
In either square the extra blank lies strictly between them. -/
theorem no_straddle (hf : lineSupport F (side x) ∈ supports p a b)
    (li : entry F x false = i) (rj : entry F x true = j)
    (ia : i < a) (aj : a < j) (jp : j < p) : False := by
  let s := side x
  let t := time (localSite x)
  change lineSupport F s ∈ supports p a b at hf
  have adj : pos F s t j = pos F s t i + 1 := by
    rw [← li,← rj]
    simp [s,t,pos_entry]
  by_cases ht : t ≤ p*p
  · have := first_blanks hf ht ia (aj.trans jp)
    have := first_blanks hf ht aj jp
    omega
  let z := (pos F s (length p)).symm (p+a)
  have hz : pos F s (length p) z = p+a := apply_symm_apply _ _
  have hi : pos F s (length p) i = p+i := fixed_end hf (ia.trans (aj.trans jp)) ia.ne
  have hj : pos F s (length p) j = p+j := fixed_end hf jp aj.ne'
  have ht' : t ≤ length p := (time_lt _).le
  have := last_blanks (i := i) (j := z) hf (le_of_not_ge ht) ht' (by omega) (by omega) (by omega)
  have := last_blanks (i := z) (j := j) hf (le_of_not_ge ht) ht' (by omega) (by omega) (by omega)
  omega

/-- Without a same-label repair, a fixed earlier input of weight
at least two forces the later input to be the very next blank. -/
theorem early_next (ha : a < p) (hf : lineSupport F (side x) ∈ supports p a b)
    (hx : x ∈ F) (no : ¬ LineRepair a b F x)
    (li : entry F x false = i) (rj : entry F x true = j) (ia : i+1 < a) : j = i+1 := by
  by_contra ne
  have hu := time_lt (localSite x)
  have hp := ia.trans ha
  have lt := fixed_order hf (show i < i+1 by omega) hp (by omega) ia.ne hu.le
  have adj : pos F (side x) (time (localSite x)) j =
      pos F (side x) (time (localSite x)) i + 1 := by rw [← li,← rj]; simp [pos_entry]
  have diff := (pos F (side x) (time (localSite x))).injective.ne ne
  have left : pos F (side x) (time (localSite x)) j <
      pos F (side x) (time (localSite x)) (i+1) := by omega
  obtain ⟨_,_,finish⟩ := forced_orders hf hx rfl rfl
    ((erase_entry F x false).trans li) ((erase_entry F x true).trans rj) no
  have lt' := finish (by
    by_cases h : p*p ≤ time (localSite x)
    · exact .inl h
    have mid := left_of_fixed hf hp ia.ne (le_of_not_ge h)
      (show p*p ≤ length p by unfold length; omega) left
    exact .inr (iff_of_true ((blank_join hf (by omega : i < p)).mpr (by omega))
      (mid.trans ((blank_join hf hp).mpr ia))))
  have endlt := left_of_fixed hf hp ia.ne hu.le le_rfl left
  rw [fixed_end hf (by omega : i < p) (by omega)] at lt'
  rw [fixed_end hf hp ia.ne] at endlt
  omega

/-- The reverse bound for a late fixed blank of weight at most minus
two. The preceding fixed path bounds the earlier input back to time zero. -/
theorem late_prev (hf : lineSupport F (side x) ∈ supports p a b)
    (hx : x ∈ F) (no : ¬ LineRepair a b F x)
    (li : entry F x false = i) (rj : entry F x true = j) (aj : a+1 < j) (jp : j < p) :
    i = j-1 := by
  by_contra ne
  have hu := time_lt (localSite x)
  have kp : j-1 < p := by omega
  have ka : j-1 ≠ a := by omega
  have lt := fixed_order hf (show j-1 < j by omega) jp ka (by omega) hu.le
  have adj : pos F (side x) (time (localSite x)) j =
      pos F (side x) (time (localSite x)) i + 1 := by rw [← li,← rj]; simp [pos_entry]
  have diff := (pos F (side x) (time (localSite x))).injective.ne ne
  have right : pos F (side x) (time (localSite x)) (j-1) <
      pos F (side x) (time (localSite x)) i := by omega
  obtain ⟨_,start,_⟩ := forced_orders hf hx rfl rfl
    ((erase_entry F x false).trans li) ((erase_entry F x true).trans rj) no
  have lt' := start (by
    by_cases h : time (localSite x) < p*p
    · exact .inl h
    have mid := right_of_fixed hf kp ka (le_of_not_gt h) hu.le right
    exact .inr (iff_of_false (fun h => by have := (blank_join hf kp).mp (mid.trans h); omega)
      (fun h => by have := (blank_join hf jp).mp h; omega)))
  have first : j-1 < i := right_of_fixed hf kp ka (Nat.zero_le _) hu.le right
  omega

/-- **Lemma 6.** A contact with no same-label repair has charge at
most one. This works for any allowed line with `a < p`. -/
theorem localCharge_le_one (ha : a < p) (hf : lineSupport F (side x) ∈ supports p a b)
    (hx : x ∈ F) (no : ¬ LineRepair a b F x) : localCharge a F x ≤ 1 := by
  have early := early_next ha hf hx no rfl rfl
  have late := late_prev hf hx no rfl rfl
  by_cases h : entry F x false + 1 < a
  · unfold localCharge weight
    rw [early h]
    split_ifs <;> omega
  by_cases k : a+1 < entry F x true ∧ entry F x true < p
  · unfold localCharge weight
    rw [late k.1 k.2]
    split_ifs <;> omega
  have sep : ¬ (entry F x false < a ∧ a < entry F x true ∧ entry F x true < p) :=
    fun e => no_straddle hf rfl rfl e.1 e.2.1 e.2.2
  unfold localCharge weight
  split_ifs <;> omega

/-- Nonfixed paths, including the extra blank on each side, have
weight zero. -/
theorem weight_onLine (h : onLine p a i) : weight p a i = 0 := by
  unfold weight
  split
  next e => simp [h.2 e]
  · rfl

/-- **Lemma 5.** The two charges at a shared ridge sum to zero.
For equal labels the ordered comparisons are reversed. For distinct
labels all four entries are nonfixed. -/
theorem cancel {F G : Finset (Site (a+b+1))} {x y : Site (a+b+1)}
    (hf : F ∈ circularFacets a b) (hg : G ∈ circularFacets a b)
    (hx : x ∈ F) (hy : y ∈ G) (ne : x ≠ y) (hr : F.erase x = G.erase y) :
    charge a b F x + charge a b G y = 0 := by
  have hs := side_eq_of_shared hf hg hx hy hr
  have f := facet_line hf (side x)
  have g := facet_line hg (side y)
  unfold charge localCharge
  rw [← hs,← erase_entry F x false,← erase_entry F x true,← erase_entry G y false,
    ← erase_entry G y true,← hr]
  rw [← hs] at g
  by_cases eq : label (lineSupport F (side x)) = label (lineSupport G (side x))
  · have u := opposite_entries_of_label_general f (by rw [← hs]; exact g) hx hy ne hr hs
      (by rw [← hs]; exact eq)
    rw [u false,u true]
    simp
  have u := fun c => weight_onLine (entry_onLine f g hx hy rfl hr.symm rfl hs.symm eq c)
  have v := fun c => weight_onLine (entry_onLine g f hy hx hr.symm rfl hs.symm rfl (Ne.symm eq) c)
  rw [u,u,v,v]
  simp

/-- The charge at any ordinary facet deletion with a unique completion
is at most one. The same-label repair would extend to a full facet. -/
theorem unshared {F : Finset (Site (a+b+1))} {x : Site (a+b+1)}
    (hf : F ∈ circularFacets a b) (hx : x ∈ F)
    (no : ¬ ∃ G ∈ circularFacets a b, G ≠ F ∧ F.erase x ⊆ G) :
    charge a b F x ≤ 1 :=
  localCharge_le_one (by split <;> omega) (facet_line hf _) hx
    (fun h => no (shared_of_lineRepair (a := a) (b := b) hf hx h))

end SymFun.HookRibbon.Circular.Tours.Ridge
