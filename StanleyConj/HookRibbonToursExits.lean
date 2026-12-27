import StanleyConj.HookRibbonToursCycles
import StanleyConj.HookRibbonToursJoin
import StanleyConj.HookRibbonToursParity
import StanleyConj.HookRibbonToursShelling
import StanleyConj.HookRibbonToursStack

/-!
# The circuit assertion from the exits of one line

We reduce the circuit assertion of GPT Astra 6.3, `mixed_hook_tours.md`,
§3 at `6a9e64d` (unpublished), to the fixed exits and physical arcs of
`bdd_circular_ridges.md`, §§2–3, equation (4) at `52e4bc7` (unpublished).
The deduction uses the parity of the actual grid permutation and the
forest bound for compatible labels. No separate assertion about which
sides the two open paths join is needed.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Equiv.Perm

variable {p a b : ℕ}

/-- The exit position of an entry on a single line. We evaluate on
the first side of a pair with that support on both sides. -/
def exitPos (S : Finset (LSite p)) : Perm ℕ :=
  pos (S.disjSum S) false (length p)

/-- The joined permutation of a line depends only on its own support. -/
theorem pos_line (L R : Finset (LSite p)) (s : Bool) (t : ℕ) :
    pos (L.disjSum R) s t =
      pos ((if s then R else L).disjSum (if s then R else L)) false t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pos,pos,ih]
    congr 1
    have eq (x : LSite p) :
        (if lineSite s x ∈ L.disjSum R then Equiv.refl ℕ else
          Equiv.swap (lower p t) (lower p t+1)) =
        (if lineSite false x ∈ (if s then R else L).disjSum (if s then R else L)
          then Equiv.refl ℕ else Equiv.swap (lower p t) (lower p t+1)) := by
      cases s <;> simp [lineSite]
    simp only [move,siteAt]
    by_cases h : t < length p ∧ cell p t % p < p ∧ cell p t / p < p ∧
        cell p t % p + (decide (p*p ≤ t)).toNat ≤ cell p t / p
    · rw [dite_eq_left h, dite_eq_left h]
      exact eq ⟨(decide (p*p ≤ t),⟨cell p t % p,h.2.1⟩,⟨cell p t / p,h.2.2.1⟩),h.2.2.2⟩
    · rw [dite_eq_right h, dite_eq_right h]

/-- Fixed blank exits and the inclusion of physical-to-physical paths
in the label, on a single line. Proved for the ordinary ranks as
`lineExits_holds` and for all ranks as `lineExits_general`, in
`HookRibbonToursCircuits`.
The fixed exits are equation (4) of `bdd_circular_ridges.md`, §3.
A physical X input `i` going to position `j < p` ends at local Y index
`p-1-j` because the second grid runs in reverse. -/
def LineExits (p u v : ℕ) : Prop :=
  ∀ S ∈ supports p u v,
    (∀ i < p, i ≠ u → exitPos S i = p+i) ∧
    ∀ i < p, exitPos S (p+i) < p → arcAt p (label S) i (exitPos S (p+i))

/-- The two single-line requirements can be checked entirely in the
forward grids. Blank inputs have complementary indices in the two grids.
A physical input in each grid meets the other only along a label arc. -/
theorem lineExits_iff_forward {u v : ℕ} : LineExits p u v ↔
    ∀ S ∈ supports p u v,
      (∀ i < p, i ≠ u →
        forward S false (p*p) i + forward S true (p*p) (p-1-i) + 1 = 2*p) ∧
      ∀ i < p, ∀ j < p,
        forward S false (p*p) (p+i) + forward S true (p*p) (2*p-1-j) + 1 = 2*p →
        arcAt p (label S) i j := by
  have meet (S : Finset (LSite p)) {e j : ℕ} (he : e < 2*p) (hj : j < 2*p) :
      forward S false (p*p) e + forward S true (p*p) (2*p-1-j) + 1 = 2*p ↔
        exitPos S e = j := by
    rw [← join_iff S he]
    unfold exitPos
    omega
  have blank (S : Finset (LSite p)) {i : ℕ} (hi : i < p) :
      forward S false (p*p) i + forward S true (p*p) (p-1-i) + 1 = 2*p ↔
        exitPos S i = p+i := by
    rw [show p-1-i = 2*p-1-(p+i) by omega]
    exact meet S (by omega) (by omega)
  constructor
  · intro h S hs
    obtain ⟨hb,ha⟩ := h S hs
    refine ⟨fun i hi ne => (blank S hi).mpr (hb i hi ne),?_⟩
    intro i hi j hj hjoin
    have eq := (meet S (e := p+i) (j := j) (by omega) (by omega)).mp hjoin
    rw [← eq]
    exact ha i hi (by omega)
  · intro h S hs
    obtain ⟨hb,ha⟩ := h S hs
    refine ⟨fun i hi ne => (blank S hi).mp (hb i hi ne),?_⟩
    intro i hi hj
    apply ha i hi _ hj
    exact (meet S (e := p+i) (j := exitPos S (p+i)) (by omega) (by omega)).mpr rfl

/-- A cycle on the finite slots gives the exact number and uniqueness
of visits required in `SlotCircuit`. -/
theorem slotCircuit_of_cycle {F : Finset (Site (a+b+1))}
    (σ : Perm (Slot (a+b+1))) (hs : ∀ z, readSlot (σ z) = nextSlot a b F (readSlot z))
    (cy : σ.IsCycleOn (univ : Finset (Slot (a+b+1)))) :
    SlotCircuit a b F := by
  let z : Slot (a+b+1) := (false,decide (a = 0),⟨0,by omega⟩)
  have hz : readSlot z = firstBlank a := by simp [readSlot,z,firstBlank]
  have eq (n : ℕ) : slot a b F n = readSlot ((σ ^ n) z) := by
    induction n with
    | zero => exact hz.symm
    | succ n ih =>
      rw [pow_succ',mul_apply,hs,← ih]
      exact Function.iterate_succ_apply' _ _ _
  have cnt : (univ : Finset (Slot (a+b+1))).card = 4*(a+b+1) := by
    simp [Slot,Blank]
    ring
  have hmem (w : Slot (a+b+1)) : w ∈ (univ : Finset (Slot (a+b+1))) := mem_univ _
  constructor
  · rw [eq,← cnt,cy.pow_card_apply (hmem z),hz]
  · intro s i hi
    obtain ⟨w,hw⟩ := exists_read s hi
    obtain ⟨m,hm,e⟩ := cy.exists_pow_eq (hmem z) (hmem w)
    refine ⟨m,⟨by omega, by rw [eq,e,hw]⟩,?_⟩
    rintro k ⟨hk,he⟩
    rw [eq,← hw,← e] at he
    have mod := (cy.pow_apply_eq_pow_apply (hmem z)).mp (read_injective he)
    exact mod.eq_of_lt_of_lt (by omega) hm

/-- Only outputs in the first half enter a physical input of the next
word. The remaining outputs always lead to a blank. -/
theorem physical_output {s : Bool} {j : ℕ}
    (h : a+b+1 ≤ (connect a b s j).2) : j < a+b+1 := by
  have blank (u : Bool) (i : ℕ) : (nextBlank a b u i).2 < a+b+1 := by
    cases u <;> simp [nextBlank,firstBlank] <;> split_ifs <;> simp <;> omega
  by_contra ne
  simp only [connect,ite_eq_right ne] at h
  split_ifs at h <;> exact (blank _ _).not_ge h

/-- The grid path statements suffice for the full circuit of §3. In
particular no assumption on how the two open paths end is required.
The permutation sign excludes two distinct cycles through the extra blanks. -/
theorem slotCircuit_of_exits
    {L R : Finset (LSite (a+b+1))}
    (hl : L ∈ supports (a+b+1) a b) (hr : R ∈ supports (a+b+1) b a)
    (hc : compatible (a+b+1) (label L) (label R) = true)
    (h₀ : LineExits (a+b+1) a b) (h₁ : LineExits (a+b+1) b a) :
    SlotCircuit a b (L.disjSum R) := by
  let p := a+b+1
  let S := fun s : Bool => if s then R else L
  have hf : L.disjSum R ∈ circularFacets a b := mem_image.mpr
    ⟨(L,R),mem_filter.mpr ⟨mem_product.mpr ⟨hl,hr⟩,hc⟩,rfl⟩
  obtain ⟨σ,sg,hs⟩ := odd_slot_perm hf
  have out (c s : Bool) (i : Fin p) :
      readSlot (σ (c,s,i)) = connect a b s (exitPos (S s) ((if c then p else 0)+i.val)) := by
    rw [hs,nextSlot,pos_line]
    rfl
  have fixed (w : Blank p) (hx : w ≠ extra a b false) (hy : w ≠ extra a b true) :
      σ (false,w) = (false,advance a b w) := by
    obtain ⟨s,i⟩ := w
    have ne : i.val ≠ (if s then b else a) := by
      cases s <;> simp [extra,Fin.ext_iff] at hx hy ⊢ <;> assumption
    have ex : exitPos (S s) i = p+i.val := by
      cases s
      · exact (h₀ L hl).1 _ i.isLt ne
      · exact (h₁ R hr).1 _ i.isLt ne
    apply read_injective
    rw [out]
    simp only [Bool.false_eq_true,ite_false,Nat.zero_add,ex]
    have eq : connect a b s (p+i.val) = nextBlank a b s i := by
      unfold connect
      change (if p+i.val < p then _ else if p+i.val-p = _ then _ else _) = _
      simp [ne]
      congr 1
      omega
    rw [eq,← advance_eq a b (s,i)]
    simp [readSlot]
  have physical (s : Bool) (i : Fin p) (h : (σ (true,s,i)).1 = true) :
      ∃ j : Fin p, σ (true,s,i) = (true,!s,j) ∧
        arcAt p (if s then label R else label L) i j := by
    let j := exitPos (S s) (p+i.val)
    have ej : readSlot (σ (true,s,i)) = connect a b s j := out true s i
    have hj : j < p := by
      apply physical_output (a := a) (b := b) (s := s)
      rw [← ej]
      simp [readSlot,h]
    refine ⟨⟨j,hj⟩,read_injective ?_,?_⟩
    · rw [ej]
      simp [readSlot,connect,show j < a+b+1 from hj]
    · cases s
      · exact (h₀ L hl).2 _ i.isLt hj
      · exact (h₁ R hr).2 _ i.isLt hj
  apply slotCircuit_of_cycle σ hs
  apply one_orbit σ (by simp [Slot,Blank]) sg (false,extra a b false) (false,extra a b true)
  intro z
  obtain ⟨w,hw⟩ := orbit_has_blank hc σ physical z
  exact (blank_coverage a b σ fixed w).imp (fun h => h.trans hw.symm) (fun h => h.trans hw.symm)

/-- **Reduction of the facet circuit assertion to one line**, for all
ordinary ranks. The two instances use opposite orders of the ranks. -/
theorem facetCircuits_of_lineExits (h₀ : LineExits (a+b+1) a b)
    (h₁ : LineExits (a+b+1) b a) : FacetCircuits a b := by
  intro F hf
  obtain ⟨⟨L,R⟩,hm,rfl⟩ := mem_image.mp hf
  obtain ⟨h,hc⟩ := mem_filter.mp hm
  obtain ⟨hl,hr⟩ := mem_product.mp h
  exact slotCircuit_of_exits hl hr hc h₀ h₁

end SymFun.HookRibbon.Circular.Tours
