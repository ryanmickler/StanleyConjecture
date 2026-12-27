import StanleyConj.HookRibbonLargeLinkTriangleReturn

/-!
# Rooted visits in the two triangles of one line

For §6 of GPT Astra 6.3, *Integral mixed differences for every hook by
a shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`
(unpublished), the two disjoint transpositions can come in either
time order. The sign at each omitted letter uses the original pair.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv Hexagon

variable {p a : ℕ} {s : Bool} {T : Finset (Site p)} {C D V : Finset ℕ} {r : ℕ → ℕ}
  {q : Pattern} {root : ℕ} {c : Choice} {N : PairedNames T s C D} {b : Bool}

/-- For disjoint switches the second comparison also uses the
original inputs. -/
theorem Pattern.Wins.before (w : q.Wins V r root) (sep : Disjoint q.first.pair q.second.pair)
    {x y : ℕ} (m : (x,y) ∈ q.names) :
    (q.visits V r root).idxOf x < (q.visits V r root).idxOf y := by
  simp only [Pattern.names,Letter.names,mem_insert,mem_singleton,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact w.2.1
  · have h := w.2.2
    rw [Letter.away (disjoint_left.mp sep.symm (show q.second.lo ∈ q.second.pair from
      mem_insert_self _ _)),Letter.away (disjoint_left.mp sep.symm
      (show q.second.hi ∈ q.second.pair from mem_insert_of_mem (mem_singleton_self _)))] at h
    exact h

namespace PairedNames

/-- The original ordered comparison on side `b` in a given choice. -/
def comparison (N : PairedNames T s C D) (c : Choice) (b : Bool) :=
  (N.name (b,edge c b), N.name (b,Hexagon.next (edge c b)))

/-- The first letter belongs to side `b` and the second to its
opposite. The choice records their positions in the cyclic orders. -/
structure Fits (N : PairedNames T s C D) (q : Pattern) (b : Bool) (c : Choice) : Prop where
  first : q.first.names = N.comparison c b
  second : q.second.names = N.comparison c (!b)

/-- Either ordered comparison is one of the pattern's two names. -/
theorem Fits.mem (h : N.Fits q b c) (d : Bool) : N.comparison c d ∈ q.names := by
  simp only [Pattern.names,h.first,h.second,mem_insert,mem_singleton]
  cases b <;> cases d <;> simp

/-- In the cyclic numbering, an internal switch has the exact
three-name action on its side, and fixes the opposite side. -/
theorem flip {w : Letter} (h : w.names = N.comparison c b) (d : Bool) (i : Fin 3) :
    w.flip (N.name (d,i)) =
      N.name (d,if d = b then switch (edge c d) i else i) := by
  have e := Prod.mk.inj h
  rw [Letter.flip,e.1,e.2,swap_apply_def]
  simp only [N.inj.eq_iff,Prod.mk.injEq]
  by_cases eq : d = b
  · subst d
    simp only [true_and,↓reduceIte,switch]
    split_ifs <;> rfl
  · simp [eq]

/-- The two transpositions act independently on the two triples. -/
theorem Fits.act (h : N.Fits q b c) (x : Input) :
    q.act (N.name x) = N.name (x.1,switch (edge c x.1) x.2) := by
  obtain ⟨d,i⟩ := x
  rw [Pattern.act,flip h.first,flip h.second]
  cases b <;> cases d <;> simp

/-- The rooted visit lists agree under the numbering, without any
assumption on the time order between the triangles. -/
theorem Fits.visits (h : N.Fits q b c) (size : V.card = 6)
    {f : Input → Input} (hf : ∀ x, N.name (f x) = r (N.name x)) (z : Input) :
    (Hexagon.visits f z c).map N.name = q.visits V r (N.name z) := by
  have sem : Function.Semiconj N.name (Hexagon.step f c) (r ∘ q.act) := by
    intro x
    rw [Hexagon.step,hf,Function.comp_apply,h.act]
  simp only [Hexagon.visits,List.map_map,Pattern.visits,itinerary,size]
  congr 1
  funext i
  exact sem.iterate_right i z

/-- The six names are distinct, so renaming leaves every first
occurrence index unchanged. -/
theorem idx (N : PairedNames T s C D) (t : Input) (l : List Input) :
    (l.map N.name).idxOf (N.name t) = l.idxOf t := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases eq : x = t
    · subst x; simp
    simp [eq,N.inj.ne eq,ih]

/-- Every winning pattern yields an accepted choice of the
finite six-name test, including the circuit requirement. -/
theorem Fits.accepts (h : N.Fits q b c) (size : V.card = 6)
    (img : univ.image N.name = V) {f : Input → Input}
    (hf : ∀ x, N.name (f x) = r (N.name x)) (z : Input)
    (sep : Disjoint q.first.pair q.second.pair) (w : q.Wins V r (N.name z)) :
    Hexagon.accepts f z c = true := by
  refine List.all_eq_true.mpr fun d _ => Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mpr fun i _ => List.contains_iff_mem.mpr ?_,decide_eq_true ?_⟩
  · have m := w.1 (N.name (d,i)) (img ▸ mem_image_of_mem N.name (mem_univ _))
    rw [← h.visits size hf] at m
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp m
    exact N.inj eq ▸ ht
  · have m := w.before sep (h.mem d)
    rw [← h.visits size hf,N.idx,N.idx] at m
    exact m

end PairedNames

end SymFun.HookRibbon.Circular.Tours.LargeLink
