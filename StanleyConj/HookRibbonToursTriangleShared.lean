import StanleyConj.HookRibbonToursRidgeSlots
import StanleyConj.HookRibbonToursInteriorResidual

/-!
# Compatibility of the repairs in a triangle

We prove the compatibility step in §3, Lemma 3 of
`residual_tour.md` at `3424741` and §§3–4 of `mixed_hook_tours.md`
at `6a9e64d`. Given the two alternative repairs on one line, exactly
one of them restores a facet of the two-line complex. The one-line
construction is a hypothesis here and is proved as
`nonfixedRepairs_holds` in `HookRibbonToursInteriorRepairs`.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Equiv.Perm

variable {p a b i j : ℕ} {F : Finset (Site p)} {x : Site p}
  {v w : Slot p} {σ : Perm (Slot p)} {d : Bool → ℕ → Bool × ℕ}

/-- Each available switch different from the deleted one gives a
distinct completion of the ridge on the specified line. It is a
facet of the pair exactly when it restores the single circuit. -/
theorem AvailableSwitch.candidate
    (h : AvailableSwitch (if side x then b else a) (if side x then a else b)
      (F.erase x) (side x) i j)
    (rule : CircuitRule p a b d) (hf : F ∈ pairedFacets p a b)
    (hr : ReadsSlots d (F.erase x) σ) (hi : readSlot v = (side x,i))
    (hj : readSlot w = (side x,j)) (ne : changeAt (F.erase x) x ≠ swap i j) :
    ∃ y : Site p, y ∉ F ∧ changeAt (F.erase x) y = swap i j ∧
      (insert y (F.erase x) ∈ pairedFacets p a b ↔
        (σ * swap v w).IsCycleOn (univ : Finset (Slot p))) := by
  obtain ⟨y,hy,hn,hl,he⟩ := h
  have miss : y ∉ F := by
    intro m
    have e : y = x := by_contra fun e => hn (mem_erase.mpr ⟨e,m⟩)
    exact ne (e ▸ he)
  refine ⟨y,miss,he,rule.paired_iff ?_ ?_⟩
  · intro t
    by_cases ht : t = side x
    · subst t
      exact hl
    have hy' : t ≠ side y := hy ▸ ht
    rw [← line_erase_other (insert y (F.erase x)) hy',erase_insert hn,line_erase_other F ht]
    exact paired_line hf t
  · apply (readsSlots_repair_iff (mem_insert_self _ _) (erase_insert hn) hy he hi hj).mpr
    simpa [mul_assoc] using hr

/-- Two different input numbers on one side determine distinct slots. -/
theorem slots_ne {s : Bool} (hi : readSlot v = (s,i)) (hj : readSlot w = (s,j))
    (hne : i ≠ j) : v ≠ w := by
  intro e
  exact hne (Prod.mk.inj (hi.symm.trans ((congrArg readSlot e).trans hj))).2

/-- **Selecting the compatible switch.** Two alternatives may be
available only on condition that they restore a full circuit.
This version allows the ordinary rank exception for the extra
endpoints. -/
theorem shared_of_cycle_switches {k : ℕ} (rule : CircuitRule p a b d)
    (hf : F ∈ pairedFacets p a b) (hx : x ∈ F)
    (hi : i < 2*p) (hj : j < 2*p) (hk : k < 2*p) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (he : changeAt (F.erase x) x = swap i j)
    (avail : ∀ l, l = i ∨ l = j → ∀ (r : Perm (Slot p)) (v w : Slot p),
      ReadsSlots d (F.erase x) r → readSlot v = (side x,l) → readSlot w = (side x,k) →
      (r * swap v w).IsCycleOn (univ : Finset (Slot p)) →
      AvailableSwitch (if side x then b else a) (if side x then a else b)
        (F.erase x) (side x) l k) :
    ∃ G ∈ pairedFacets p a b, G ≠ F ∧ F.erase x ⊆ G := by
  obtain ⟨u,hu⟩ := exists_read (side x) hi
  obtain ⟨v,hv⟩ := exists_read (side x) hj
  obtain ⟨w,hw⟩ := exists_read (side x) hk
  obtain ⟨τ,ht,cy⟩ := rule.2 _ hf
  let ρ := τ * swap u v
  have hr : ReadsSlots d (F.erase x) ρ :=
    (readsSlots_repair_iff hx rfl rfl he hu hv).mp ht
  have original : (ρ * swap u v).IsCycleOn (univ : Finset (Slot p)) := by
    simpa [ρ,mul_assoc] using cy
  have alt := triangle_cycle_iff (slots_ne hu hv ij) (slots_ne hu hw ik)
    (slots_ne hv hw jk) original
  have restore (l : ℕ) (hl : l = i ∨ l = j) (t : Slot p) (ht : readSlot t = (side x,l))
      (hc : (ρ * swap t w).IsCycleOn (univ : Finset (Slot p)))
      (ne : changeAt (F.erase x) x ≠ swap l k) :
      ∃ G ∈ pairedFacets p a b, G ≠ F ∧ F.erase x ⊆ G := by
    have chosen := avail l hl ρ t w hr ht hw hc
    obtain ⟨y,hy,_,py⟩ := chosen.candidate rule hf hr ht hw ne
    exact ⟨_,py.mpr hc,fun e => hy (e ▸ mem_insert_self _ _),subset_insert _ _⟩
  by_cases h' : (ρ * swap v w).IsCycleOn (univ : Finset (Slot p))
  · apply restore j (.inr rfl) v hv h'
    rw [he]
    intro e
    exact ik (by simpa using DFunLike.congr_fun e j)
  · apply restore i (.inl rfl) u hu (alt.mpr h')
    rw [he]
    intro e
    exact jk (by simpa using DFunLike.congr_fun e i)

/-- **Compatibility in the triangle of repairs.** For a facet with a
triangle on one line, one of the other two repairs and only one is
compatible with the unchanged line. This gives a second facet at
the ridge without imposing connectivity of links. -/
theorem shared_of_triangle (rule : CircuitRule p a b d)
    (hf : F ∈ pairedFacets p a b) (hx : x ∈ F)
    (h : TriangleRepairs (if side x then b else a) (if side x then a else b) F x) :
    ∃ G ∈ pairedFacets p a b, G ≠ F ∧ F.erase x ⊆ G := by
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk,he,h₁,h₂⟩ := h
  apply shared_of_cycle_switches rule hf hx hi hj hk ij ik jk he
  intro l hl _ _ _ _ _ _ _
  rcases hl with rfl | rfl
  · exact h₁
  · exact h₂

/-- Same-label repairs and triangles suffice for every contact
of two nonfixed paths, in either rank convention. -/
theorem CircuitRule.nonfixedShared (rule : CircuitRule p a b d)
    (rep : NonfixedRepairs p a b) : NonfixedShared p a b := by
  intro F hf x hx hn
  rcases rep _ hf _ hx hn with h | h
  · exact shared_of_lineRepair hf hx h
  · exact shared_of_triangle rule hf hx h

end SymFun.HookRibbon.Circular.Tours
