import StanleyConj.HookRibbonToursInteriorRepairs
import StanleyConj.HookRibbonConnectedSites

/-!
# Lifting the resolutions of a joined word to a common ridge

The deletion step of GPT Astra 6.3, *Interval bounds and changes of
matching in the hook degeneration*, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, Theorem 2, §5, and
*A Boolean interval partition of the residual circular complex*,
unpublished `residual_tour.md` at `786eebf`,
§4, Lemma 5. We use actual largest supports as witnesses for the two
labels. This includes perfect physical labels in the residual case.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Connected

variable {p a b i j k l : ℕ} {P R S T : Finset (LSite p)}

/-- Stopping a crossing in a single square word inserts exactly the
triangular site at that time. No contact of the input is removed. -/
theorem stopped_sites_line (R : Finset (LSite p)) (z : LSite p) :
    sites p (stopAt (R.disjSum R) false (time z)) = insert z R := by
  ext v
  rw [mem_sites,stopAt,lineSupport_disjSum,mem_insert]
  change (if time v = time z then true else contactAt R _ _) = true ↔ _
  by_cases e : v = z
  · subst v; simp
  rw [ite_eq_right (show time v ≠ time z from fun h => e (local_time_inj h)),or_iff_right e,← mem_sites,sites_contactAt]

/-- Two joined words passing the endpoint tests and with the same
terminal permutation have the same halves at the join. -/
theorem OrderedEnds.same_top {C D : Decisions} {U V : ℕ → Perm ℕ}
    (h : OrderedEnds p a U) (g : OrderedEnds p a V)
    (run : RunsJoined p C U) (ref : RunsJoined p D V) (e : U (length p) = V (length p))
    (z : ℕ) : U (p*p) z < p ↔ V (p*p) z < p := by
  by_cases out : 2*p ≤ z
  · rw [run.first le_rfl,ref.first le_rfl]
    change finish p C false z < p ↔ finish p D false z < p
    rw [finish_fixed C false out,finish_fixed D false out]
  by_cases fixed : z < p ∧ z ≠ a
  · rw [(h.fixed _ fixed.1 fixed.2).2,(g.fixed _ fixed.1 fixed.2).2]
  have line : onLine p a z := ⟨by omega,fun _ => by omega⟩
  rw [← not_le,← not_le,h.block _ line,g.block _ line,e]

/-- If exchanging the partners of two interleaving inputs gives the
permutation of a largest support, there is a triangular contact giving
its label as soon as the crossing word has at least the ridge size.
The upper bound on the ridge size follows from the witness. -/
theorem lift_resolution (hs : S ∈ supports p a b)
    (ord : OrderedEnds p a (pos (R.disjSum R) false))
    (hi : onLine p a i) (hj : onLine p a j) (ne : i ≠ j)
    (cross : Interleaves (R.disjSum R) false i j)
    (out : (swap i j).trans (exitPos R) = exitPos S) :
    R.card + 1 ≤ S.card ∧
    (S.card ≤ R.card + 1 → ∃ z ∉ R, insert z R ∈ supports p a b ∧
      label (insert z R) = label S) := by
  obtain ⟨t,ht,step,test⟩ := resolve_interleaving ord hi hj ne cross
  have run := runs_stopped step
  have witness : lineSupport (S.disjSum S) false ∈ supports p a b := by
    simpa only [lineSupport_disjSum,Bool.false_eq_true,ite_false] using hs
  have eq : stopped (R.disjSum R) false t i j (length p) =
      pos (S.disjSum S) false (length p) := by
    rw [stopped,ite_eq_left ht]
    exact out
  have m := run.matches witness eq
    (test.same_top (ordered_support witness) run (runs_pos _ _) eq)
  rw [lineSupport_disjSum] at m
  change Matches S _ at m
  obtain ⟨z,hz⟩ := site_of_later ht (test.later run)
  have fresh : z ∉ R := by
    have ab := (switch_at_time (y := Sum.inl z) ne rfl hz step).1
    simpa using ab
  have size : (sites p (stopAt (R.disjSum R) false t)).card = R.card + 1 := by
    rw [← hz,stopped_sites_line,card_insert_of_notMem fresh]
  have le := m.card_le hs
  rw [size] at le
  refine ⟨le,fun h => ⟨z,fresh,?_⟩⟩
  have result := m.support_label hs (size.trans (le.antisymm h))
  rwa [← hz,stopped_sites_line] at result

/-- **Common ridge over prescribed sites.** A joined crossing word
containing the prescribed sites and using at most one more crossing
than a largest support gives adjacent representatives for any two
different witnessed resolutions. The rank sum is unrestricted. -/
theorem lift_common_ridge (hs : S ∈ supports p a b) (ht : T ∈ supports p a b)
    (diff : label S ≠ label T) (prescribed : P ⊆ R)
    (size : S.card ≤ R.card + 1)
    (ord : OrderedEnds p a (pos (R.disjSum R) false))
    (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k) (hl : onLine p a l)
    (ij : i ≠ j) (kl : k ≠ l)
    (c : Interleaves (R.disjSum R) false i j) (d : Interleaves (R.disjSum R) false k l)
    (e : (swap i j).trans (exitPos R) = exitPos S)
    (f : (swap k l).trans (exitPos R) = exitPos T) :
    ∃ U ∈ supports p a b, ∃ V ∈ supports p a b, label U = label S ∧ label V = label T ∧
      P ⊆ U ∧ P ⊆ V ∧ U ≠ V ∧ (U ∩ V).card + 1 = V.card := by
  have same := (mem_supports.mp ht).1.trans (mem_supports.mp hs).1.symm
  obtain ⟨x,hx,s,es⟩ := (lift_resolution hs ord hi hj ij c e).2 size
  obtain ⟨y,hy,t,et⟩ := (lift_resolution ht ord hk hl kl d f).2 (same.le.trans size)
  have ne : insert x R ≠ insert y R := fun eq => diff (es.symm.trans ((congrArg label eq).trans et))
  have xy : x ≠ y := by rintro rfl; exact ne rfl
  refine ⟨_,s,_,t,es,et,prescribed.trans (subset_insert _ _),
    prescribed.trans (subset_insert _ _),ne,?_⟩
  have inter : insert x R ∩ insert y R = R := by ext z; simp; grind
  rw [inter,card_insert_of_notMem hy]

end SymFun.HookRibbon.Circular.Tours
