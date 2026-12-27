import StanleyConj.HookRibbonConnectedDiagramLength

/-!
# The grid family on the extended circle

Theorem 1 of GPT Astra 6.3, *Interval bounds and changes of matching in the hook
degeneration*, unpublished `bdd_circular_intervals.md` at `52e4bc7`, §§1 and 4, and the
family step of *A Boolean interval partition of the residual circular complex*,
`residual_tour.md` at `2253b1a`, §4, Lemma 5. The threshold test works for every
prescription. When P extends to a largest support, the family is given by a positroid rank
as required in the circle formulation of S1.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular Circular.Tours Circular.Connected

variable {p a b : ℕ} {o : Bool} {x : ℕ → ℕ} {P S : Finset (LSite p)}

/-- A matching satisfying the interval tests has a realization of
the required size and ranks. This argument does not assume any
previous realization of x or even that P is extendible. -/
theorem represents_of_tests (hp : p = a+b+o.toNat)
    (nc : NC (range (p+1)) x) (cnt : count x (range (p+1)) = a+1)
    (tests : Tests a P x) (z : ZeroTest p o x) : ∃ S, Represents a b P S x := by
  have le : a ≤ p := by omega
  obtain ⟨E,d⟩ := exists_diagram nc cnt le
  obtain ⟨R,sub,ord,rfl,σ,τ,cut,short,size⟩ := d.realize cnt le tests
  have card := d.card nc cnt ord cut short size
  have run : RunsJoined p (contactAt R) (pos (R.disjSum R) false) := by
    simpa only [lineSupport_disjSum,Bool.false_eq_true,ite_false] using
      runs_pos (R.disjSum R) false
  have extras (e : p = a+b+1) : pos (R.disjSum R) false (length p) a ≠ p+a := by
    have flag : o = true := by cases o <;> simp at hp ⊢; omega
    exact d.extra (by omega) (by rwa [← flag])
  have later : Later p (contactAt R) := ord.later run
  have face := Later.face later
    (ord.blanks run (a := a) (b := b) (by cases o <;> simp at hp <;> omega) extras)
  rw [sites_contactAt] at face
  have m := (mem_supports (r₀ := a) (r₁ := b)).mpr ⟨card,face⟩
  refine ⟨R,m,sub,(grid_double m).same_iff_physical.mpr ?_⟩
  intro i hi
  rw [mate_succ]
  exact d.physical i hi

/-- **Single-side interval description**, including empty families.
For arbitrary prescribed sites the represented partitions are exactly
the noncrossing (a+1)-block partitions satisfying the threshold tests
and, only in ordinary ranks, having a nonsingleton zero block. -/
theorem represents_iff_tests (hp : p = a+b+o.toNat) :
    (∃ S, Represents a b P S x) ↔ NC (range (p+1)) x ∧ count x (range (p+1)) = a+1 ∧
      Tests a P x ∧ ZeroTest p o x := by
  refine ⟨?_,fun h => represents_of_tests hp h.1 h.2.1 h.2.2.1 h.2.2.2⟩
  rintro ⟨S,hs,sub,same⟩
  have fam := (grid_system hs sub).family_iff.mpr
    ⟨grid_nc hs,grid_count hs,tests_of_support hs sub⟩
  obtain ⟨n,c,g⟩ := (grid_system hs sub).family_iff.mp (fam.rename same)
  refine ⟨n,c,g,?_⟩
  rintro rfl
  obtain ⟨i,hi,ne,e⟩ := ordinary_zero hp hs
  exact ⟨i,hi,ne,(same (mem_range.mpr (by omega)) hi).mp e⟩

/-- Any nonempty system of bases for the two interval bounds gives
the desired rank description, including the ordinary zero test. -/
theorem gridFamily_of_system (hp : p = a+b+o.toNat)
    (sys : IntervalSystem (range (p+1)) (a+1) (Caps p (a+1) (gridCounts P))) :
    GridFamily o a b P (gridRank a P) := by
  refine ⟨sys.positroid,fun x => ?_⟩
  rw [represents_iff_tests hp,gridRank,sys.family_iff]
  exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩,fun h => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩⟩

/-- **The GridFamily input to Proposition 7.** Any one largest
support containing P supplies the nonemptiness hypothesis in
Lemma 2 of the positroids note. The rank depends only on a and P.
This covers both rank sums and zero ranks. -/
theorem gridFamily_holds (hp : p = a+b+o.toNat) (hs : S ∈ supports p a b) (sub : P ⊆ S) :
    GridFamily o a b P (gridRank a P) :=
  gridFamily_of_system hp (grid_system hs sub)

/-- The ordinary grid family, excluding singleton 0. -/
theorem ordinary_gridFamily (hp : p = a+b+1) (hs : S ∈ supports p a b) (sub : P ⊆ S) :
    GridFamily true a b P (gridRank a P) :=
  gridFamily_holds hp hs sub

/-- The residual grid family, allowing a perfect physical label. -/
theorem residual_gridFamily (hp : p = a+b) (hs : S ∈ supports p a b) (sub : P ⊆ S) :
    GridFamily false a b P (gridRank a P) :=
  gridFamily_holds hp hs sub

end SymFun.HookRibbon.Circle
