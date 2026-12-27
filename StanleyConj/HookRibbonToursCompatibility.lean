import StanleyConj.HookRibbonToursPhysicalArcs
import StanleyConj.HookRibbonToursTriangle
import StanleyConj.HookRibbonResidualComplete

/-!
# A single slot circuit characterizes compatibility

This gives the converse in Lemma 2 of `residual_tour.md` at
`3424741`, §2 and the same criterion for the ordinary ranks of
`mixed_hook_tours.md` at `6a9e64d`, §3. Count the number of whole
words needed to reach the next blank. These counts decrease on all
physical transitions, so the component scan accepts the two labels.
The argument is independent of the rule for reconnecting blanks.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Equiv.Perm

variable {p a b : ℕ} {F : Finset (Site p)} {σ : Perm (Slot p)}
  {d : Bool → ℕ → Bool × ℕ}

/-- The permutation reads the whole word on the input side and then
applies the specified connection rule to the exit position. -/
def ReadsSlots (d : Bool → ℕ → Bool × ℕ) (F : Finset (Site p)) (σ : Perm (Slot p)) : Prop :=
  ∀ z, readSlot (σ z) = d (readSlot z).1 (pos F (readSlot z).1 (length p) (readSlot z).2)

/-- The two properties needed from a connection rule. Physical outputs
enter the opposite line. Every compatible pair gives a single cycle. -/
def CircuitRule (p a b : ℕ) (d : Bool → ℕ → Bool × ℕ) : Prop :=
  (∀ s j, j < p → d s j = (!s,p+j)) ∧
  ∀ F ∈ pairedFacets p a b, ∃ σ : Perm (Slot p),
    ReadsSlots d F σ ∧ σ.IsCycleOn (univ : Finset (Slot p))

/-- A slot permutation consisting of one cycle provides a height
on the physical positions by counting steps to a blank. -/
theorem height_of_cycle (cy : σ.IsCycleOn (univ : Finset (Slot p))) :
    ∃ h : ℕ → ℕ, ∀ (s : Bool) (i j : Fin p), σ (true,s,i) = (true,!s,j) →
      h (physicalX p (!s) j.val) < h (physicalX p s i.val) := by
  classical
  have ex (z : Slot p) : ∃ n : ℕ, ((σ^n) z).1 = false := by
    obtain ⟨n,h⟩ := (cy.2 (mem_univ z) (mem_univ (false,z.2))).exists_nat_pow_eq
    exact ⟨n,by rw [h]⟩
  let dist := fun z => Nat.find (ex z)
  have step (z : Slot p) (hz : z.1 = true) : dist (σ z) < dist z := by
    have h := Nat.find_spec (ex z)
    change ((σ ^ dist z) z).1 = false at h
    generalize dist z = n at h ⊢
    cases n with
    | zero => simp [hz] at h
    | succ m =>
      rw [pow_succ,mul_apply] at h
      exact Nat.lt_succ_of_le (Nat.find_min' (ex (σ z)) h)
  let f : Blank p → ℕ := fun w => physicalX p w.1 w.2.val
  let g : Blank p → ℕ := fun w => dist (true,w)
  have inj : Function.Injective f := physicalX_injective
  refine ⟨Function.extend f g (fun _ => 0), ?_⟩
  intro s i j he
  change Function.extend f g (fun _ => 0) (f (!s,j)) <
    Function.extend f g (fun _ => 0) (f (s,i))
  rw [inj.extend_apply,inj.extend_apply]
  have hs := step (true,s,i) rfl
  rw [he] at hs
  exact hs

/-- **Converse circuit criterion.** For two largest supports, a full
slot circuit implies their labels are compatible. Only physical
outputs of the connection rule matter in this direction. -/
theorem paired_of_cycle
    (hd : ∀ s j, j < p → d s j = (!s,p+j))
    (hs : ∀ s, lineSupport F s ∈ supports p (if s then b else a) (if s then a else b))
    (hr : ReadsSlots d F σ) (cy : σ.IsCycleOn (univ : Finset (Slot p))) :
    F ∈ pairedFacets p a b := by
  have hf : (lineSupport F false).disjSum (lineSupport F true) = F := by
    ext x
    cases x <;> simp [lineSupport,lineSite]
  refine mem_image.mpr ⟨(lineSupport F false,lineSupport F true),
    mem_filter.mpr ⟨mem_product.mpr ⟨hs false,hs true⟩,?_⟩,hf⟩
  obtain ⟨h,dec⟩ := height_of_cycle cy
  apply compatible_of_height _ _ h
  intro s i j arc
  have hm : arcAt p (label (lineSupport F s)) i.val j.val := by
    cases s <;> exact arc
  have hpos := (exitPos_iff_arcAt_general (hs s) i.isLt j.isLt).mpr hm
  unfold exitPos at hpos
  rw [← pos_support] at hpos
  apply dec
  apply read_injective
  rw [hr]
  change d s (pos F s (length p) (p + i.val)) = (!s,p+j.val)
  rw [hpos,hd _ _ j.isLt]

/-- A permutation reading the given grid is uniquely determined by
the word and its connection rule. -/
theorem ReadsSlots.unique {τ : Perm (Slot p)} (hs : ReadsSlots d F σ)
    (ht : ReadsSlots d F τ) : σ = τ := by
  ext z : 1
  exact read_injective ((hs z).trans (ht z).symm)

/-- For a pair of largest supports, the component test in `pairedFacets`
is equivalent to the full cycle condition on any permutation reading it. -/
theorem CircuitRule.paired_iff (rule : CircuitRule p a b d)
    (hs : ∀ s, lineSupport F s ∈ supports p (if s then b else a) (if s then a else b))
    (hr : ReadsSlots d F σ) :
    F ∈ pairedFacets p a b ↔ σ.IsCycleOn (univ : Finset (Slot p)) := by
  refine ⟨fun hf => ?_, paired_of_cycle rule.1 hs hr⟩
  obtain ⟨τ,ht,cy⟩ := rule.2 _ hf
  rwa [hr.unique ht]

/-- The residual connection rule gives the circuit criterion in
all positive residual ranks. -/
theorem Residual.circuitRule (ha : 0 < a) (hb : 0 < b) :
    CircuitRule (a+b) a b (residualConnect a b) := by
  refine ⟨fun s j hj => by simp [residualConnect,hj], ?_⟩
  intro F hf
  obtain ⟨⟨L,R⟩,hm,rfl⟩ := mem_image.mp hf
  obtain ⟨h,hc⟩ := mem_filter.mp hm
  obtain ⟨hl,hr⟩ := mem_product.mp h
  obtain ⟨τ,ht,cy,_⟩ := cycle_of_exits ha hb hl hr hc
    (lineExits_general _ _ _) (lineExits_general _ _ _)
  exact ⟨τ,ht,cy⟩

/-- The ordinary connection rule gives the circuit criterion at
every rank, including when one rank is zero. -/
theorem circuitRule (a b : ℕ) : CircuitRule (a+b+1) a b (connect a b) := by
  refine ⟨fun s j hj => by simp [connect,hj], ?_⟩
  intro G hg
  obtain ⟨τ,_,ht⟩ := odd_slot_perm (a := a) (b := b) (F := G) hg
  have hc := facetCircuits_holds a b G hg
  obtain ⟨w,hw⟩ := exists_read (p := a+b+1) (firstBlank a).1
    (i := (firstBlank a).2) (by simp [firstBlank])
  have eq (n : ℕ) : readSlot ((τ^n) w) = slot a b G n := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      rw [pow_succ',mul_apply,ht,ih]
      exact (Function.iterate_succ_apply' _ _ _).symm
  have all (z : Slot (a+b+1)) : τ.SameCycle w z := by
    obtain ⟨m,⟨_,he⟩,_⟩ := hc.2 (readSlot z).1 (readSlot z).2 (read_lt z)
    have hz : (τ^m) w = z := read_injective ((eq m).trans he)
    rw [← hz,sameCycle_pow_right]
  refine ⟨τ, ht, ?_, fun i _ j _ => (all i).symm.trans (all j)⟩
  rw [coe_univ]
  exact τ.bijective.bijOn_univ

end SymFun.HookRibbon.Circular.Tours
