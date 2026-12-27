import StanleyConj.HookRibbonToursInteriorParity

/-!
# Three interleaving paths at a nonfixed deletion

We construct the three paths in the proof of Lemma 3 of GPT Astra 6.3,
*A Boolean interval partition of the residual circular complex*,
unpublished `residual_tour.md` at `8709e14`, §3. The argument applies
to both rank conventions and does not require uniqueness of the third
path. We recover actual repairs from their endpoint orders separately.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j k t : ℕ} {F R : Finset (Site p)} {x : Site p} {s : Bool}

/-- For a deletion without a same-label alternative the two
formerly noncrossing arcs interleave after switching partners.
The comparison orders at the ends also give the two new blocks.
Here `x,y` were paired with `v,u`, respectively. -/
theorem deletion_arcs {x y u v : ℕ} {early : Prop} [Decidable early]
    (xy : x ≠ y) (xv : x ≠ v) (yu : y ≠ u) (join : x < v → y < u)
    (start : early ∨ (x < v ↔ y < u) → x < y)
    (finish : ¬early ∨ (x < v ↔ y < u) → u < v) :
    ¬ uncrossed x u y v ∧
    ((if early then y < u else x < v) ↔ x < u) ∧
    ((if early then x < v else y < u) ↔ y < v) := by
  unfold uncrossed insideArc at *
  grind (splits := 20)

/-- The one-switch formula leaves each input outside the transposition
unchanged at every time. -/
theorem pos_other (hx : x ∈ F) (hr : F.erase x = R) (hs : side x = s)
    (hi : entry R x false = i) (hj : entry R x true = j)
    (ki : k ≠ i) (kj : k ≠ j) (t : ℕ) :
    pos F s t k = pos R s t k := by
  subst s R
  by_cases e : time (localSite x) < t
  · rw [pos_after hx e,hi,hj,swap_apply_of_ne_of_ne ki kj]
  · rw [pos_before F x (le_of_not_gt e)]

/-- A largest support has the correct halves and endpoints. -/
theorem ordered_support (hf : lineSupport F s ∈ supports p a b) :
    OrderedEnds p a (pos F s) := by
  refine ⟨fun z hz ne => ⟨fixed_end hf hz ne,blank_join hf hz⟩,?_⟩
  intro z hz
  rw [join_order hf hz,pos_support F s (length p)]
  rfl

/-- A nonfixed contact without a same-label alternative gives a ridge
with the prescribed block orientations, and interleaving switched paths. -/
theorem ordered_deletion (hf : lineSupport F (side x) ∈ supports p a b)
    (hx : x ∈ F) (hr : F.erase x = R) (hs : side x = s)
    (hi : entry R x false = i) (hj : entry R x true = j)
    (li : onLine p a i) (lj : onLine p a j) (no : ¬ LineRepair a b F x) :
    OrderedEnds p a (pos R s) ∧ Interleaves R s i j := by
  have ne : i ≠ j := by rw [← hi,← hj]; exact entries_ne _ _
  obtain ⟨ord,pre,post⟩ := forced_orders hf hx hr hs hi hj no
  rw [hs] at hf
  let X := Xcoord p
  let Y := fun z => Ycoord p (exitPos (lineSupport F s) z)
  have half : SameHalf F s i j ↔ (X i < Y i ↔ X j < Y j) := by
    unfold SameHalf
    rw [← join_order hf li,← join_order hf lj]
    omega
  have block : X i < Y i → X j < Y j :=
    fun e => (join_order hf lj).mp (((join_order hf li).mpr e).trans ord.le)
  have first : time (localSite x) < p*p ∨ (X i < Y i ↔ X j < Y j) → X i < X j :=
    fun h => (x_order li lj).mpr (pre (h.imp_right half.mpr))
  have last : ¬ time (localSite x) < p*p ∨ (X i < Y i ↔ X j < Y j) → Y j < Y i := by
    intro h
    have e := post (h.imp le_of_not_gt half.mpr)
    rw [pos_support] at e
    exact (y_order hf lj li).mpr e
  obtain ⟨cross,l,r⟩ := deletion_arcs (u := Y j) (v := Y i) (x_ne li lj ne)
    xy_ne xy_ne block first last
  unfold Y at l r cross
  have same {k : ℕ} := pos_other (k := k) hx hr hs hi hj
  obtain ⟨outI,outJ⟩ := repair_positions hx hr hs hi hj (length p)
  rw [ite_eq_left (time_lt _),pos_support F] at outI outJ
  change exitPos (lineSupport F s) i = _ at outI
  change exitPos (lineSupport F s) j = _ at outJ
  obtain ⟨cutI,cutJ⟩ := repair_positions hx hr hs hi hj (p*p)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z hz za
    have zi : z ≠ i := by rintro rfl; exact za (li.2 hz)
    have zj : z ≠ j := by rintro rfl; exact za (lj.2 hz)
    rw [← same zi zj,← same zi zj]
    exact (ordered_support hf).fixed z hz za
  · intro z hz
    rcases eq_or_ne z i with rfl|zi
    · rw [← outJ,← l,← join_order hf lj,← join_order hf li,cutI,cutJ]
      split <;> rfl
    rcases eq_or_ne z j with rfl|zj
    · rw [← outI,← r,← join_order hf lj,← join_order hf li,cutI,cutJ]
      split <;> rfl
    rw [← same zi zj,← same zi zj]
    exact (ordered_support hf).block z hz
  · unfold Interleaves
    rw [← outJ,← outI]
    exact cross

/-- Any third chord crossing one switched chord must cross the other.
Its endpoints were on the same side of both original chords. -/
theorem common_interleaving {x y z u v w : ℕ}
    (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w)
    (uz : u ≠ z) (uw : u ≠ w) (vz : v ≠ z) (vw : v ≠ w)
    (l : uncrossed x v z w) (r : uncrossed y u z w) (c : ¬ uncrossed x u z w) :
    ¬ uncrossed y v z w := by
  have l' := uncrossed_symm xz xw vz vw l
  have r' := uncrossed_symm yz yw uz uw r
  intro bad
  have e := uncrossed_symm yz yw vz vw bad
  exact c (uncrossed_symm xz.symm uz.symm xw.symm uw.symm
    (show uncrossed z w x u from l'.trans (e.symm.trans r')))

/-- The ridge after a nonfixed deletion without a same-label repair
contains three pairwise interleaving chords, two from the deleted
comparison. -/
theorem crossing_triangle (hf : lineSupport F (side x) ∈ supports p a b)
    (hx : x ∈ F) (hr : F.erase x = R) (hs : side x = s)
    (hi : entry R x false = i) (hj : entry R x true = j)
    (li : onLine p a i) (lj : onLine p a j) (no : ¬ LineRepair a b F x) :
    OrderedEnds p a (pos R s) ∧ ∃ k, onLine p a k ∧ k ≠ i ∧ k ≠ j ∧
      Interleaves R s i k ∧ Interleaves R s j k := by
  obtain ⟨ord,cross⟩ := ordered_deletion hf hx hr hs hi hj li lj no
  obtain ⟨k,lk,ki,kj,c⟩ := second_neighbour ord li lj cross
  refine ⟨ord,k,lk,ki,kj,c,?_⟩
  rw [hs] at hf
  obtain ⟨l,r⟩ := repair_positions hx hr hs hi hj (length p)
  have t := pos_other hx hr hs hi hj ki kj (length p)
  rw [ite_eq_left (time_lt _)] at l r
  rw [pos_support F] at l r t
  change exitPos (lineSupport F s) i = _ at l
  change exitPos (lineSupport F s) j = _ at r
  change exitPos (lineSupport F s) k = _ at t
  unfold Interleaves at c ⊢
  rw [← r,← t] at c
  rw [← l,← t]
  exact common_interleaving (x_ne li lk ki.symm) xy_ne (x_ne lj lk kj.symm) xy_ne
    xy_ne.symm (y_ne hf lj lk kj.symm) xy_ne.symm (y_ne hf li lk ki.symm)
    (extended_uncrossed hf li lk ki.symm) (extended_uncrossed hf lj lk kj.symm) c

end SymFun.HookRibbon.Circular.Tours
