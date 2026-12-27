import StanleyConj.HookRibbonConnectedGridJoined

/-!
# Grid compatibility is circle complementarity

The circle model in §2 of the unpublished `shelling.md` at `787214f`, translation
1, using Proposition 8 of GPT Astra 6.3, *Interval bounds and changes of matching
in the hook degeneration*, `bdd_circular_intervals.md` at `52e4bc7`, §6, and
Lemma 2 of *A Boolean interval partition of the residual circular complex*,
`residual_tour.md` at `2253b1a`, §2. The flag o is true for ordinary ranks and
false for residual ranks.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular

variable {p a b : ℕ} {o : Bool} {L R : Finset (LSite p)} {t x : ℕ → ℕ}

/-- The fixed partition after reflection and the appropriate cut
has exactly the complementary number of blocks in both conventions. -/
theorem opposite_count (hp : p = a+b+o.toNat) (hr : R ∈ supports p b a) :
    count (opposite p o (gridBlocks b R)) (range (p+1)) = b+1+o.toNat := by
  cases o
  · exact (count_mirror _ _).trans (grid_count hr)
  · change count (isolate (gridBlocks b R ∘ mirror p)) _ = b+1+1
    obtain ⟨i,hi,ne,e⟩ := ordinary_zero (show p = b+a+1 by simp at hp; omega) hr
    have h : ∃ k ∈ range (p+1), k ≠ 0 ∧
        (gridBlocks b R ∘ mirror p) 0 = (gridBlocks b R ∘ mirror p) k :=
      ⟨_,mirror_mem hi,mt (mirror_eq_zero hi).mp ne,by simp [mirror_twice hi,e]⟩
    rw [count_isolate h,count_mirror,grid_count hr]

/-- **The grid compatibility test in both conventions.** The opposite
partition is reflected on 1 through p. In ordinary ranks only, 0 is
then made a singleton on the fixed side. No positivity hypothesis on
either rank is required. -/
theorem compatible_iff_complementary (hp : p = a+b+o.toNat)
    (hl : L ∈ supports p a b) (hr : R ∈ supports p b a) :
    compatible p (label L) (label R) ↔
      Complementary (range (p+1)) (opposite p o (gridBlocks b R)) (gridBlocks a L) := by
  refine ⟨fun hc => ⟨?_,?_⟩,compatible_of_complementary hl hr⟩
  · rw [grid_count hl,opposite_count hp hr,card_range]
    omega
  · cases o
    · exact joined_residual hl hr hc
    · exact joined_ordinary hp hl hr hc

/-- The same test with the right side moving and the left label fixed. -/
theorem compatible_iff_complementary_right (hp : p = a+b+o.toNat)
    (hl : L ∈ supports p a b) (hr : R ∈ supports p b a) :
    compatible p (label L) (label R) ↔
      Complementary (range (p+1)) (opposite p o (gridBlocks a L)) (gridBlocks b R) :=
  (compatible_swap hl hr).trans (compatible_iff_complementary (by omega : p = b+a+o.toNat) hr hl)

/-- **Ordinary ranks**, keeping 0 in the moving partition alone. -/
theorem ordinary_compatible_iff (hp : p = a+b+1)
    (hl : L ∈ supports p a b) (hr : R ∈ supports p b a) :
    compatible p (label L) (label R) ↔
      Complementary (range (p+1)) (isolate (gridBlocks b R ∘ mirror p)) (gridBlocks a L) :=
  compatible_iff_complementary (o := true) hp hl hr

/-- **Residual ranks**, keeping the original zero blocks even for
a perfect physical matching. -/
theorem residual_compatible_iff (hp : p = a+b)
    (hl : L ∈ supports p a b) (hr : R ∈ supports p b a) :
    compatible p (label L) (label R) ↔
      Complementary (range (p+1)) (gridBlocks b R ∘ mirror p) (gridBlocks a L) :=
  compatible_iff_complementary (o := false) hp hl hr

/-- When the moving zero block meets the physical points, joining
after cutting the other zero block is equivalent to joining on the
physical points. -/
theorem joined_cut_iff {A : Finset ℕ} (ha : 0 ∉ A) (hx : x 0 ∈ A.image x) :
    Joined (insert 0 A) (isolate t) x ↔ Joined A t x := by
  have fresh : isolate t 0 ∉ A.image (isolate t) := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact ha (((isolate_eq.mp e).2.mpr rfl) ▸ hi)
  constructor
  · intro h P pt px
    exact h.delete ha fresh hx P (fun _ _ hi hj e => pt hi hj (isolate_eq.mp e).1) px
  · intro h P pt px
    obtain ⟨k,hk,e⟩ := mem_image.mp hx
    have sub := subset_insert 0 A
    have old : Invariant A t P := by
      intro i j hi hj eq
      exact pt (sub hi) (sub hj) (isolate_eq.mpr ⟨eq,iff_of_false
        (fun z => ha (z ▸ hi)) (fun z => ha (z ▸ hj))⟩)
    have all (i : ℕ) (hi : i ∈ insert 0 A) : P i ↔ P k := by
      rcases mem_insert.mp hi with rfl|hi
      · exact px (mem_insert_self _ _) (sub hk) e.symm
      · exact h P old (fun _ _ hu hv => px (sub hu) (sub hv)) i hi k hk
    exact fun i hi j hj => (all i hi).trans (all j hj).symm

/-- **Proposition 8 on the physical vertices.** Remove 0 on both
sides. The remaining partitions are complementary exactly when the
original grid labels are compatible. -/
theorem physical_compatible_iff (hp : p = a+b+1)
    (hl : L ∈ supports p a b) (hr : R ∈ supports p b a) :
    compatible p (label L) (label R) ↔
      Complementary ((range (p+1)).erase 0) (gridBlocks b R ∘ mirror p) (gridBlocks a L) := by
  let A := (range (p+1)).erase 0
  have ha : 0 ∉ A := notMem_erase _ _
  have e : insert 0 A = range (p+1) := insert_erase (mem_range.mpr (by omega))
  have old (x : ℕ → ℕ) (h : ∃ i ∈ range (p+1), i ≠ 0 ∧ x 0 = x i) :
      x 0 ∈ A.image x ∧ count x A = count x (range (p+1)) := by
    obtain ⟨i,hi,n,eq⟩ := h
    have mem : x 0 ∈ A.image x := mem_image.mpr ⟨_,mem_erase.mpr ⟨n,hi⟩,eq.symm⟩
    exact ⟨mem,by rw [← e,count,count,image_insert,insert_eq_of_mem mem]⟩
  obtain ⟨m,l⟩ := old _ (ordinary_zero hp hl)
  obtain ⟨i,hi,n,eq⟩ := ordinary_zero (show p = b+a+1 by omega) hr
  have r := (old (gridBlocks b R ∘ mirror p)
    ⟨_,mirror_mem hi,mt (mirror_eq_zero hi).mp n,by simp [mirror_twice hi,eq]⟩).2
  have j := joined_cut_iff (t := gridBlocks b R ∘ mirror p) ha m
  rw [e] at j
  have ca : A.card = p := by unfold A; simp
  rw [ordinary_compatible_iff hp hl hr,Complementary,Complementary,j]
  apply and_congr_left
  intro _
  change count _ _ + count (opposite p true (gridBlocks b R)) _ = _ ↔
    count _ A + count _ A = A.card + 1
  rw [l,r,count_mirror,grid_count hl,grid_count hr,ca,card_range,
    opposite_count (o := true) hp hr]
  simp
  omega

end SymFun.HookRibbon.Circle
