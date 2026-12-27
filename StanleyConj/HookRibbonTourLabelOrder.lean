import StanleyConj.HookRibbonTourSign

/-!
# One order for every realization of a matching label

Fix the opposite line in the one-line case of Theorem 7,
`mixed_hook_tours.md` at `6a9e64d`, §6. The label determines the
exit permutation on the variable line. Hence it fixes the entire
slot circuit and the order of first visits, including after one
more contact has been prescribed. The same argument works for the
residual complex of `residual_tour.md` at `559f43b`, §5.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Tours.LargeLink Equiv Finset

variable {p n a b : ℕ} {s : Bool}

/-- Put U on line s and O on the opposite line. -/
def withLine (s : Bool) (U O : Finset (LSite p)) :=
  if s then O.disjSum U else U.disjSum O

/-- Restriction to the chosen line recovers its prescribed set. -/
theorem line_withLine (s : Bool) (U O : Finset (LSite p)) :
    lineSupport (withLine s U O) s = U := by
  cases s <;> simp [withLine,lineSupport_disjSum]

/-- Reconstruct a site set from its two line restrictions. -/
theorem withLine_supports (s : Bool) (F : Finset (Site p)) :
    withLine s (lineSupport F s) (lineSupport F (!s)) = F := by
  ext x
  cases s <;> cases x <;> simp [withLine,lineSupport,lineSite]

/-- With the opposite line fixed, a site on the chosen line belongs
to the combined set exactly when its local site belongs to U. -/
theorem mem_withLine {U O : Finset (LSite p)} {z : LSite p} :
    lineSite s z ∈ withLine s U O ↔ z ∈ U := by
  cases s <;> simp [lineSite,withLine]

/-- Enlarging the prescribed set on the variable line enlarges the
combined set with the same opposite line. -/
theorem withLine_mono {P U : Finset (LSite p)} (h : P ⊆ U) (s : Bool) (O : Finset (LSite p)) :
    withLine s P O ⊆ withLine s U O := by
  intro x hx
  cases s <;> cases x <;> simp [withLine] at hx ⊢ <;> first | exact hx | exact h hx

variable {P S T O : Finset (LSite (n+1))}
  {σ : Perm (Slot (n+1))} {w : Slot (n+1)} {d : Bool → ℕ → Bool × ℕ}
  {π : Fin (n+1+n+1) ↪ ℕ} {M : Machine (Site (n+1)) State}

/-- The same permutation reads the slots after replacing one line
by another realization of its matching label. -/
theorem read_of_label (read : ReadsSlots d (withLine s S O) σ)
    (hs : S ∈ supports (n+1) a b) (ht : T ∈ supports (n+1) a b) (hl : label T = label S) :
    ReadsSlots d (withLine s T O) σ := by
  intro z
  rw [read,pos_support (withLine s S O),pos_support (withLine s T O)]
  change d _ (exitPos _ _) = d _ (exitPos _ _)
  have e := exitPos_eq_of_label_general hs ht hl.symm
  cases s <;> cases h : (readSlot z).1 <;> simp [withLine,lineSupport_disjSum,e]

/-- With no additional sites on the opposite line, positivity over
the prescribed set is equivalent to the priority test on the
variable line. -/
theorem VisitOrder.positive_iff (ord : VisitOrder σ w s π) (m : SlotMachine M d w)
    (read : ReadsSlots d (withLine s T O) σ) (hp : P ⊆ T) :
    PositiveTrace P T π ↔ M.PositiveOver (withLine s P O) (withLine s T O) := by
  have sign (z : LSite (n+1)) := ord.sign m read z
  simp only [line_withLine] at sign
  rw [positiveTrace_iff hp]
  constructor
  · intro pos
    refine ⟨withLine_mono hp _ _,?_⟩
    intro x hx h
    have side' : side x = s := by
      cases s <;> cases x <;> simp [side,withLine] at h hx ⊢ <;> contradiction
    have e : x = lineSite s (localSite x) := by rw [← side']; cases x <;> rfl
    generalize localSite x = z at e
    subst x
    exact (sign _).mpr (pos z (mem_withLine.mp hx) (fun hz => h (mem_withLine.mpr hz)))
  · exact fun pos z hz h => (sign z).mp
      (pos.2 _ (mem_withLine.mpr hz) (fun x => h (mem_withLine.mp x)))

/-- **One order per admissible label.** With the opposite support O
fixed, choose any representative S that gives a facet. Every support
of its label gives a facet, and one priority order tests positivity
for every such support and every prescribed subset. -/
theorem order_for_label (m : SlotMachine M d w) (rule : CircuitRule (n+1) a b d)
    (hf : withLine s S O ∈ pairedFacets (n+1) a b) :
    ∃ π, ∀ T ∈ supports (n+1) (if s then b else a) (if s then a else b),
      label T = label S → withLine s T O ∈ pairedFacets (n+1) a b ∧
        ∀ P ⊆ T, PositiveTrace P T π ↔ M.PositiveOver (withLine s P O) (withLine s T O) := by
  obtain ⟨σ,read,cy⟩ := rule.2 _ hf
  obtain ⟨π,ord⟩ := exists_visitOrder cy w s
  have hs := paired_line hf s
  rw [line_withLine] at hs
  refine ⟨π,?_⟩
  intro T ht hl
  have r := read_of_label read hs ht hl
  refine ⟨paired_of_cycle rule.1 ?_ r cy,fun _ hp => ord.positive_iff m r hp⟩
  intro c
  by_cases h : c = s
  · subst c
    rwa [line_withLine]
  · have e : lineSupport (withLine s T O) c = lineSupport (withLine s S O) c := by
      cases s <;> cases c <;> simp [withLine,lineSupport_disjSum] at h ⊢
    rw [e]
    exact paired_line hf c

end SymFun.HookRibbon.Circular.Connected
