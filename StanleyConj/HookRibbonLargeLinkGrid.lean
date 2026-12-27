import StanleyConj.HookRibbonLargeLinkEnds
import StanleyConj.HookRibbonConnectedLabels
import StanleyConj.HookRibbonToursMoving
import StanleyConj.HookRibbonResidualRidges

/-!
# Extreme changes for the actual joined grid permutations

GPT Astra 6.3, *Integral mixed differences for every hook by a shelling of
the circular complex*, `mixed_hook_tours.md` at `6a9e64d`, Theorem 7, §6,
"A fixed label" and "The crossing graph when the label varies". The
argument here also applies to the line of *A Boolean interval partition
of the residual circular complex*, `residual_tour.md` at `8709e14`, §5
(unpublished). We compute the two omissions on the original paths
of the grid and use `Connected.top_iff` for their actual halves.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {p a b d : ℕ} {s : Bool} {X : Finset (Finset (Site p))}
  {T F G : Finset (Site p)} {x y u v : Site p}

/-- The first-block assignments of the original names at the join. -/
def topHalf (T : Finset (Site p)) (s : Bool) (i : ℕ) : Bool :=
  decide (pos T s (p*p) i < p)

/-- At a given time only a switch already passed affects the name. -/
def renameAt (T : Finset (Site p)) (x : Site p) (t : ℕ) : Perm ℕ :=
  if time (localSite x) < t then changeAt T x else 1

/-- The one-switch rule at any time, including the join. -/
theorem pos_insert (hx : x ∉ T) (hs : side x = s) (t i : ℕ) :
    pos (insert x T) s t i = pos T s t (renameAt T x t i) := by
  subst s
  unfold renameAt
  split
  · rename_i ht
    have h := pos_after (mem_insert_self x T) ht i
    rw [erase_insert hx] at h
    exact h
  · rename_i ht
    rw [pos_before (insert x T) x (le_of_not_gt ht), erase_insert hx]
    rfl

/-- Two switches in time order, with both transpositions read on the
original grid. Erase the earlier switch first, since its input names
are unaffected by the later one. -/
theorem pos_pair (h : Joins X T x y) (sx : side x = s) (sy : side y = s)
    (lt : time (localSite x) < time (localSite y)) (t i : ℕ) :
    pos (insert y (insert x T)) s t i =
      pos T s t (renameAt T y t (renameAt T x t i)) := by
  have same : renameAt (insert y T) x t = renameAt T x t := by
    have before := pos_before (insert y T) y lt.le
    rw [erase_insert h.2.2.1, sy, ← sx] at before
    simp only [renameAt, changeAt, entry, before]
  rw [insert_comm, pos_insert (by simp [h.1, h.2.1]) sx, same, pos_insert h.2.2.1 sy]

/-- Equal matching labels fix the half assignment on the actual joined
grid, including the unused positions outside the grid. -/
theorem topHalf_eq_of_label (hf : lineSupport F s ∈ supports p a b)
    (hg : lineSupport G s ∈ supports p a b)
    (eq : label (lineSupport F s) = label (lineSupport G s)) : topHalf F s = topHalf G s := by
  funext i
  unfold topHalf
  by_cases hi : i < 2*p
  · have h := Connected.top_iff hf hg eq false hi
    rw [← (support_equality_general hf).2.2.1, ← (support_equality_general hg).2.2.1,
      ← forward_first _ le_rfl, ← forward_first _ le_rfl, ← pos_support, ← pos_support] at h
    exact decide_eq_decide.mpr h
  · have outside (H : Finset (Site p)) : ¬ pos H s (p*p) i < p := by
      intro h
      have lt := entry_lt H s (t := p*p) (l := pos H s (p*p) i)
        (by unfold length; omega) (by omega)
      rw [Equiv.symm_apply_apply] at lt
      exact hi lt
    simp [outside]

/-- The shortestness test on the used letters of a one-line grid.
Repeated crossings of a pair must straddle the join and the two paths
must use different halves. -/
structure ShortLine (X : Finset (Finset (Site p))) (T : Finset (Site p)) (s : Bool) : Prop where
  line : ∀ x ∈ vertices X T, side x = s
  reduced : ∀ x ∈ vertices X T, ∀ y ∈ vertices X T, x ≠ y → changeAt T x = changeAt T y →
    ¬ (time (localSite x) < p*p ↔ time (localSite y) < p*p) ∧
      topHalf T s ∘ changeAt T x ≠ topHalf T s

/-- Instantiate the ordered word with actual joined time and grid entries. -/
def ShortLine.word (H : ShortLine X T s) : Shortest (vertices X T) where
  time x := time (localSite x)
  cut := p*p
  swap := changeAt T
  half := topHalf T s
  ordered := fun x hx y hy e => by
    by_contra ne
    exact time_ne ne ((H.line _ hx).trans (H.line _ hy).symm) e
  reduced := H.reduced

/-- Equal stack labels imply equality of the discrepancies and of the
half assignments calculated on the original word. -/
theorem ShortLine.label_eq (H : ShortLine X T s)
    (hf : ∀ A ∈ X, lineSupport A s ∈ supports p a b)
    (h : Joins X T x y) (k : Joins X T u v)
    (lt : H.word.time x < H.word.time y) (lt' : H.word.time u < H.word.time v)
    (eq : label (lineSupport (insert y (insert x T)) s) =
      label (lineSupport (insert v (insert u T)) s)) :
    H.word.label x y = H.word.label u v := by
  have left := pos_pair h (H.line _ h.vertex) (H.line _ h.symm.vertex) lt
  have right := pos_pair k (H.line _ k.vertex) (H.line _ k.symm.vertex) lt'
  have f := hf _ h.2.2.2
  have g := hf _ k.2.2.2
  apply Prod.ext
  · have e := exitPos_eq_of_label_general f g eq
    unfold exitPos at e
    rw [← pos_support, ← pos_support] at e
    have inv : changeAt T y * changeAt T x = changeAt T v * changeAt T u := by
      ext i
      have hi := DFunLike.congr_fun e i
      rw [left, right] at hi
      simp only [renameAt, time_lt, ↓reduceIte] at hi
      exact (pos T s (length p)).injective hi
    change changeAt T x * changeAt T y = changeAt T u * changeAt T v
    simpa [changeAt] using congrArg Inv.inv inv
  · funext i
    have e := congrFun (topHalf_eq_of_label f g eq) i
    unfold topHalf at e
    rw [left, right] at e
    exact e


/-- Two facets containing the extra site `x` have different stack
matchings on the given line. -/
def LabelChange (X : Finset (Finset (Site p))) (T : Finset (Site p)) (s : Bool)
    (x : Site p) : Prop :=
  ∃ y z, Joins X T x y ∧ Joins X T x z ∧
    label (lineSupport (insert y (insert x T)) s) ≠
      label (lineSupport (insert z (insert x T)) s)

/-- Each extreme supplied by the shortest word is an actual change of
matching label. In the last-site case the two insertions are reversed. -/
theorem ShortLine.change (H : ShortLine X T s)
    (hf : ∀ A ∈ X, lineSupport A s ∈ supports p a b) (he : H.word.Extreme X T x) :
    LabelChange X T s x := by
  obtain ⟨y,z,hy,hz,ord⟩ := he
  refine ⟨y,z,hy,hz,fun eq => ?_⟩
  rcases ord with ⟨lt,lt',ne⟩ | ⟨lt,lt',ne⟩
  · exact ne (H.label_eq hf hy hz lt lt' eq)
  · rw [insert_comm y x, insert_comm z x] at eq
    exact ne (H.label_eq hf hy.symm hz.symm lt lt' eq)

/-- On either rank sum the actual stack labels change at two sites
whenever the one-line word obeys the pairwise shortestness test. -/
theorem ShortLine.two_changes (H : ShortLine X T s)
    (hf : ∀ A ∈ X, lineSupport A s ∈ supports p a b) (pure : ∀ A ∈ X, A.card = d)
    (ht : T.card + 2 = d) (hi : Interior X T) (hv : (vertices X T).Nonempty) :
    ∃ x y, x ≠ y ∧ LabelChange X T s x ∧ LabelChange X T s y := by
  obtain ⟨x,y,ne,hx,hy⟩ := H.word.extremes pure ht hi hv
  exact ⟨x,y,ne,H.change hf hx,H.change hf hy⟩

/-- Two matching changes on an ordinary one-line interior link under
the shortestness test on its used letters. -/
theorem ordinary_changes {T : Finset (Site (a+b+1))}
    (H : ShortLine (circularFacets a b) T s) (ht : T.card + 2 = (a+b+1)^2 - 1)
    (hi : Interior (circularFacets a b) T) (hv : (vertices (circularFacets a b) T).Nonempty) :
    ∃ x y, x ≠ y ∧ LabelChange (circularFacets a b) T s x ∧
      LabelChange (circularFacets a b) T s y :=
  H.two_changes (fun _ h => facet_line h s) (fun _ h => card_facet h) ht hi hv

/-- The same conclusion for the residual grid, with no constraint on
the partner of the extra vertex. -/
theorem residual_changes {T : Finset (Site (a+b))}
    (H : ShortLine (residualFacets a b) T s) (ht : T.card + 2 = (a+b)^2)
    (hi : Interior (residualFacets a b) T) (hv : (vertices (residualFacets a b) T).Nonempty) :
    ∃ x y, x ≠ y ∧ LabelChange (residualFacets a b) T s x ∧
      LabelChange (residualFacets a b) T s y :=
  H.two_changes (fun _ h => Residual.facet_line h s) (fun _ h => residual_card h) ht hi hv

end SymFun.HookRibbon.Circular.Tours.LargeLink
