import StanleyConj.HookRibbonConnectedPredecessor
import StanleyConj.HookRibbonConnectedEscape

/-!
# The matching on the other side of a full line

In GPT Astra 6.3, *Integral mixed differences for every hook by a
shelling of the circular complex*, unpublished `mixed_hook_tours.md`
at `6a9e64d`, §6, each extra output closes on its own side. On the
opposite line one must skip vertex 0 in its block. In *A Boolean
interval partition of the residual circular complex*, unpublished
`residual_tour.md` at `559f43b`, §2, Lemma 2, one keeps the original
zero block. Reflection then reverses the cyclic predecessor relation.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset SymFun.HookRibbon.Circle

variable {p i j : ℕ} {x f : ℕ → ℕ}

/-- Reversal of the physical order, fixing 0, exchanges the two ends
of a cyclic predecessor pair. This includes a pair incident to 0. -/
theorem reverse_pred (hi : i ∈ range (p+1)) (h : Predecessor (range (p+1)) x i j) :
    Predecessor (range (p+1)) (x ∘ mirror p) (mirror p j) (mirror p i) := by
  refine ⟨mirror_mem hi,by simp only [Function.comp_apply,mirror_twice h.1,mirror_twice hi,h.2.1],?_⟩
  intro u hu e
  have m := mirror_mem hu
  simp only [Function.comp_apply,mirror_twice h.1] at e
  have step := h.2.2 _ m (h.2.1.trans e)
  have := mem_range.mp hi
  have := mem_range.mp h.1
  have := mem_range.mp hu
  unfold mirror at step ⊢
  split_ifs at step ⊢ <;> omega

/-- Isolate 0 for the ordinary tour. For a positive point whose
predecessor was 0, follow the predecessor at 0 one more time. -/
def closeMate (o : Bool) (f : ℕ → ℕ) (i : ℕ) :=
  if o then if i = 0 then 0 else if f i = 0 then f 0 else f i else f i

/-- The two chords ending and beginning at 0 splice to a predecessor
pair after isolating 0. The point i is the least positive point in
its block and j is the greatest. -/
theorem splice_pred (hi : i ∈ range (p+1)) (pos : i ≠ 0)
    (a : Predecessor (range (p+1)) x i 0) (b : Predecessor (range (p+1)) x 0 j) :
    Predecessor (range (p+1)) (isolate x) i j := by
  have ij := ((b.2.2 i hi a.2.1.symm).2 (Nat.zero_le j)).2
  refine ⟨b.1,isolate_eq.mpr ⟨a.2.1.trans b.2.1,by omega⟩,?_⟩
  intro u hu e
  obtain ⟨eq,z⟩ := isolate_eq.mp e
  have := (a.2.2 u hu eq).1 (by omega)
  have := (b.2.2 u hu (a.2.1.symm.trans eq)).2 (Nat.zero_le j)
  omega

/-- The ordinary first return uses the predecessor permutation of
the partition with 0 isolated. -/
theorem cut_pred (pred : ∀ u ∈ range (p+1), Predecessor (range (p+1)) x u (f u))
    (hi : i ∈ range (p+1)) :
    Predecessor (range (p+1)) (isolate x) i (closeMate true f i) := by
  by_cases z : i = 0
  · subst i
    rw [show closeMate true f 0 = 0 by simp [closeMate]]
    refine ⟨hi,rfl,?_⟩
    intro u _ e
    have := (isolate_eq.mp e).2.mp rfl
    omega
  have a := pred i hi
  by_cases e : f i = 0
  · rw [e] at a
    simpa only [closeMate,ite_true,ite_eq_right z,ite_eq_left e] using
      splice_pred hi z a (pred 0 a.1)
  simp only [closeMate,ite_true,ite_eq_right z,ite_eq_right e]
  exact ⟨a.1,isolate_eq.mpr ⟨a.2.1,by simp [z,e]⟩,
    fun u hu eq => a.2.2 u hu (isolate_eq.mp eq).1⟩

/-- On the chosen line the reflected Y is the predecessor of the
returned X in the opposite partition used for compatibility. -/
theorem exterior_pred (pred : ∀ u ∈ range (p+1), Predecessor (range (p+1)) x u (f u))
    (hi : i ∈ range (p+1)) (o : Bool) :
    Predecessor (range (p+1)) (opposite p o x) (mirror p (closeMate o f i)) (mirror p i) := by
  cases o
  · exact reverse_pred hi (pred _ hi)
  have step := reverse_pred hi (cut_pred pred hi)
  have eq (u : ℕ) (hu : u ∈ range (p+1)) :
      opposite p true x u = (isolate x ∘ mirror p) u := by
    simp [opposite,isolate,mirror_eq_zero hu]
  have mi := mirror_mem (cut_pred pred hi).1
  refine ⟨step.1,?_,?_⟩
  · rw [eq _ mi,eq _ step.1,step.2.1]
  intro u hu e
  rw [eq _ mi,eq _ hu] at e
  exact step.2.2 u hu e

end SymFun.HookRibbon.Circular.Tours.LargeLink
