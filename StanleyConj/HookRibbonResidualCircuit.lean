import StanleyConj.HookRibbonResidualPermutation

/-!
# A cyclic traversal of all residual slots

For a residual facet assume the physical exits agree with the two
labels and the nonexceptional blanks have the prescribed partners.
Every cycle contains a blank by acyclicity of the physical overlay.
Every blank belongs to a cycle through one of the two extras, hence
there are at most two cycles. The odd sign forces a single cycle.

This proves the circuit implication of `residual_tour.md` at `3424741`,
§2, Lemma 2, without requiring a separate hypothesis on the two return
sides or invoking the classification of planar boundary curves.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours.Residual

open Equiv Equiv.Perm Finset

variable {a b : ℕ}

/-- The left and right blank starts that are not fixed in the joined word. -/
def extra (ha : 0 < a) (hb : 0 < b) (s : Bool) : Blank (a+b) :=
  (s,⟨if s then b else a,by split <;> omega⟩)

/-- The blank successor reaches any specified blank from any other.
The numbering identifies it with rotation on the entire blank list. -/
theorem reach_blank (ha : 0 < a) (hb : 0 < b) (x y : Blank (a+b)) :
    ∃ k : ℕ, (advance ha hb ^ k) y = x := by
  let e := numbering ha hb
  let r := finRotate (2*(a+b))
  have hm (i : Fin (2*(a+b))) : r i ≠ i := by
    apply mem_support.mp
    rw [show r = finRotate _ from rfl,support_finRotate_of_le (by omega)]
    exact mem_univ _
  have sc : r.SameCycle (e y) (e x) :=
    ((isCycle_iff_sameCycle (hm (e y))).mp (isCycle_finRotate_of_le (by omega))).mpr (hm _)
  obtain ⟨k,hk⟩ := sc.exists_nat_pow_eq
  refine ⟨k,e.injective ?_⟩
  rw [← hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ' r,mul_apply,mul_apply,← ih]
    exact e.apply_symm_apply _

/-- If ordinary blanks advance to their prescribed successors, every
blank belongs to the cycle of one of the two extra starts. -/
theorem blank_coverage (ha : 0 < a) (hb : 0 < b) (σ : Perm (Slot (a+b)))
    (h : ∀ w, w ≠ extra ha hb false → w ≠ extra ha hb true →
      σ (false,w) = (false,advance ha hb w)) (w : Blank (a+b)) :
    σ.SameCycle (false,extra ha hb false) (false,w) ∨
    σ.SameCycle (false,extra ha hb true) (false,w) := by
  obtain ⟨n,hn⟩ := reach_blank ha hb (extra ha hb false) w
  induction n generalizing w with
  | zero =>
    have he : w = extra ha hb false := hn
    rw [he]
    exact .inl .rfl
  | succ n ih =>
    by_cases h₀ : w = extra ha hb false
    · rw [h₀]; exact .inl .rfl
    by_cases h₁ : w = extra ha hb true
    · rw [h₁]; exact .inr .rfl
    have step := ih (advance ha hb w) (by rw [← mul_apply,← pow_succ]; exact hn)
    rw [← h w h₀ h₁,sameCycle_apply_right,sameCycle_apply_right] at step
    exact step

/-- An output entering a physical slot lies in the first half
of the joined word. Blank exits advance to other blanks. -/
theorem physical_output (ha : 0 < a) (hb : 0 < b) {s : Bool} {j : ℕ}
    (h : a+b ≤ (residualConnect a b s j).2) : j < a+b := by
  by_contra ne
  simp only [residualConnect,ite_eq_right ne] at h
  cases s <;> simp [residualNextBlank] at h <;> split_ifs at h <;> simp at h <;> omega

/-- The two single-line exit rules imply that the residual slot
permutation forms one cycle in all positive ranks. Every blank other
than the two extra starts advances in a single step. -/
theorem cycle_of_exits (ha : 0 < a) (hb : 0 < b)
    {L R : Finset (LSite (a+b))}
    (hl : L ∈ supports (a+b) a b) (hr : R ∈ supports (a+b) b a)
    (hc : compatible (a+b) (label L) (label R) = true)
    (h₀ : LineExits (a+b) a b) (h₁ : LineExits (a+b) b a) :
    ∃ σ : Perm (Slot (a+b)), (∀ z, readSlot (σ z) = nextSlot a b (L.disjSum R) (readSlot z)) ∧
      σ.IsCycleOn (univ : Finset (Slot (a+b))) ∧
      ∀ w, w ≠ extra ha hb false → w ≠ extra ha hb true →
        σ (false,w) = (false,advance ha hb w) := by
  let p := a+b
  let S := fun s : Bool => if s then R else L
  have hf : L.disjSum R ∈ residualFacets a b := mem_image.mpr
    ⟨(L,R),mem_filter.mpr ⟨mem_product.mpr ⟨hl,hr⟩,hc⟩,rfl⟩
  obtain ⟨σ,sg,hs⟩ := odd_slot_perm ha hb hf
  have out (c s : Bool) (i : Fin p) :
      readSlot (σ (c,s,i)) = residualConnect a b s (exitPos (S s) ((if c then p else 0)+i.val)) := by
    rw [hs,nextSlot,pos_line]
    rfl
  have fixed (w : Blank p) (hx : w ≠ extra ha hb false) (hy : w ≠ extra ha hb true) :
      σ (false,w) = (false,advance ha hb w) := by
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
    have eq : residualConnect a b s (p+i.val) = residualNextBlank a b s i := by
      simp [residualConnect,p]
    rw [eq,← advance_eq ha hb (s,i)]
    simp [readSlot]
  have physical (s : Bool) (i : Fin p) (h : (σ (true,s,i)).1 = true) :
      ∃ j : Fin p, σ (true,s,i) = (true,!s,j) ∧
        arcAt p (if s then label R else label L) i j := by
    let j := exitPos (S s) (p+i.val)
    have ej : readSlot (σ (true,s,i)) = residualConnect a b s j := out true s i
    have hj : j < p := by
      apply physical_output ha hb (s := s)
      rw [← ej]
      simp [readSlot,h]
    refine ⟨⟨j,hj⟩,read_injective ?_,?_⟩
    · rw [ej]
      simp [readSlot,residualConnect,show j < a+b from hj]
    · cases s
      · exact (h₀ L hl).2 _ i.isLt hj
      · exact (h₁ R hr).2 _ i.isLt hj
  refine ⟨σ,hs,?_,fixed⟩
  apply one_orbit σ (by simp [Slot,Blank]) sg (false,extra ha hb false) (false,extra ha hb true)
  intro z
  obtain ⟨w,hw⟩ := orbit_has_blank hc σ physical z
  exact (blank_coverage ha hb σ fixed w).imp (fun h => h.trans hw.symm) (fun h => h.trans hw.symm)

end SymFun.HookRibbon.Circular.Tours.Residual
