import StanleyConj.HookRibbonLargeLinkChords
import StanleyConj.HookRibbonLargeLinkQuarter
import StanleyConj.HookRibbonToursInteriorResolve

/-!
# Restoring a crossing on the variable line

This is the restoration argument in GPT Astra 6.3, *Integral mixed
differences for every hook by a shelling of the circular complex*,
unpublished `mixed_hook_tours.md` at `6a9e64d`, §6, "The crossing graph
when the label varies". We compare two single omissions with prescribed
endpoints. Shortestness first separates their transpositions, then
forces interleaving when either comparison is restored.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv Boundary

variable {p a i j : ℕ} {s : Bool} {T : Finset (Site p)} {x y : Site p}
  {X : Finset (Finset (Site p))}

/-- On a line with prescribed endpoints, the output fixes all halves,
including those of the fixed blanks. -/
theorem ordered_half {F G : Finset (Site p)}
    (f : OrderedEnds p a (pos F s)) (g : OrderedEnds p a (pos G s))
    (e : pos F s (length p) = pos G s (length p)) :
    topHalf F s = topHalf G s := by
  funext k
  unfold topHalf
  apply decide_eq_decide.mpr
  by_cases h : k < 2*p
  · by_cases l : onLine p a k
    · have t := f.block k l
      rw [e] at t
      have := g.block k l
      omega
    · simp only [onLine] at l
      exact (f.fixed k (by omega) (by omega)).2.trans (g.fixed k (by omega) (by omega)).2.symm
  have outside (H : Finset (Site p)) : ¬ pos H s (p*p) k < p := by
    intro m
    have lt := entry_lt H s (t := p*p) (l := pos H s (p*p) k)
      (by unfold length; omega) (by omega)
    rw [Equiv.symm_apply_apply] at lt
    exact h lt
  simp [outside]

/-- At a used site the insertion halves are the original ones
precomposed with the partial renaming at the cut. -/
theorem ShortLine.half_insert (H : ShortLine X T s) (hx : x ∈ vertices X T) (nx : x ∉ T) :
    H.word.half ∘ H.word.before x = topHalf (insert x T) s := by
  funext k
  rw [topHalf,pos_insert nx (H.line _ hx)]
  rfl

/-- Two distinct used sites giving prescribed endpoints cannot have
the same transposition in the original shortest word. -/
theorem ShortLine.distinct (H : ShortLine X T s) (hx : x ∈ vertices X T)
    (hy : y ∈ vertices X T) (nx : x ∉ T) (ny : y ∉ T) (ne : x ≠ y)
    (f : OrderedEnds p a (pos (insert x T) s)) (g : OrderedEnds p a (pos (insert y T) s)) :
    changeAt T x ≠ changeAt T y := by
  intro eq
  apply ne
  apply H.word.single_inj hx hy eq
  rw [H.half_insert hx nx,H.half_insert hy ny]
  apply ordered_half f g
  ext k
  rw [pos_insert nx (H.line _ hx),pos_insert ny (H.line _ hy)]
  simp only [renameAt,time_lt,↓reduceIte,eq]

/-- With two different transpositions giving prescribed endpoints,
neither can move a fixed blank. Otherwise the two would agree by
uniqueness of the transposition correcting that blank. -/
theorem inputs_on_line (nx : x ∉ T) (ny : y ∉ T) (sx : side x = s) (sy : side y = s)
    (f : OrderedEnds p a (pos (insert x T) s)) (g : OrderedEnds p a (pos (insert y T) s))
    (diff : changeAt T x ≠ changeAt T y) (c : Bool) : onLine p a (entry T x c) := by
  refine ⟨entry_bound _ _ _,fun h => ?_⟩
  by_contra ne
  have e := (f.fixed _ h ne).1.trans (g.fixed _ h ne).1.symm
  rw [pos_insert nx sx,pos_insert ny sy] at e
  simp only [renameAt,time_lt,↓reduceIte] at e
  apply diff
  apply swap_unique ((pos T s (length p)).injective e)
  cases c
  · rw [swap_apply_left]; exact (entries_ne _ _).symm
  · rw [swap_apply_right]; exact entries_ne _ _

/-- The opposite pairing of the four cyclically ordered ends does
not interleave. -/
theorem Quarter.uncrossed_swap {x y u v : ℕ} (h : Quarter x y u v) :
    uncrossed x v y u := by
  unfold uncrossed insideArc
  unfold Quarter at h
  grind

/-- Restoring the crossing yields a pair of interleaving chords and
the prescribed halves. The two chords before restoration were disjoint.
Only the single omission is assumed to have ordered ends. -/
theorem NoCancellation.restore (short : NoCancellation T s) (nx : x ∉ T) (sx : side x = s)
    (ord : OrderedEnds p a (pos (insert x T) s))
    (hi : entry T x false = i) (hj : entry T x true = j) (li : onLine p a i) (lj : onLine p a j) :
    OrderedEnds p a (pos T s) ∧ (chordGraph T s a).Adj i j ∧
      ¬ (chordGraph (insert x T) s a).Adj i j := by
  have ne : i ≠ j := by rw [← hi,← hj]; exact entries_ne _ _
  obtain ⟨join,pre,post⟩ := short.forced nx sx hi hj
  let F := insert x T
  let X := Xcoord p
  let Y := fun k => Ycoord p (pos F s (length p) k)
  have half : SameHalf F s i j ↔ (X i < Y i ↔ X j < Y j) := by
    unfold SameHalf F
    rw [← ord.block _ li,← ord.block _ lj]
    omega
  have block : X i < Y i → X j < Y j :=
    fun h => (ord.block _ lj).mp (((ord.block _ li).mpr h).trans join.le)
  have first : time (localSite x) < p*p ∨ (X i < Y i ↔ X j < Y j) → X i < X j :=
    fun h => (x_order li lj).mpr (pre (h.imp_right half.mpr))
  have last : ¬time (localSite x) < p*p ∨ (X i < Y i ↔ X j < Y j) → Y j < Y i :=
    fun h => (ord.reverse_order lj li).mpr (post (h.imp le_of_not_gt half.mpr))
  have nc := Quarter.uncrossed_swap (quarter_of_join xy_ne xy_ne block first last)
  obtain ⟨cross,l,r⟩ := deletion_arcs (u := Y j) (v := Y i) (x_ne li lj ne)
    xy_ne xy_ne block first last
  have e := fun t => repair_positions (mem_insert_self _ _) (erase_insert nx) sx hi hj t
  obtain ⟨oi,oj⟩ := e (length p)
  rw [ite_eq_left (time_lt _)] at oi oj
  obtain ⟨ci,cj⟩ := e (p*p)
  unfold Y F at l r cross
  have same {k : ℕ} := pos_other (k := k) (mem_insert_self _ _) (erase_insert nx) sx hi hj
  have ends : OrderedEnds p a (pos T s) := by
    constructor
    · intro z hz za
      have zi : z ≠ i := by rintro rfl; exact za (li.2 hz)
      have zj : z ≠ j := by rintro rfl; exact za (lj.2 hz)
      rw [← same zi zj,← same zi zj]
      exact ord.fixed z hz za
    intro z hz
    rcases eq_or_ne z i with rfl|zi
    · rw [← oj,← l,← ord.block _ lj,← ord.block _ li,ci,cj]
      split <;> rfl
    rcases eq_or_ne z j with rfl|zj
    · rw [← oi,← r,← ord.block _ lj,← ord.block _ li,ci,cj]
      split <;> rfl
    rw [← same zi zj,← same zi zj]
    exact ord.block z hz
  refine ⟨ends,chord_edge ends li lj ?_,fun adj => adj.2.2.2.1 nc⟩
  unfold Interleaves
  rw [← oj,← oi]
  exact cross

end SymFun.HookRibbon.Circular.Tours.LargeLink
