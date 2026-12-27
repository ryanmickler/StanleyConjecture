import StanleyConj.HookRibbonConnectedReflection

/-!
# The cut circuit test

For GPT Astra 6.3, *Interval bounds and changes of matching in the hook
degeneration*, unpublished `bdd_circular_intervals.md` at `52e4bc7`, §6,
Proposition 8, and *A Boolean interval partition of the residual circular
complex*, `residual_tour.md` at `2253b1a`, §2, Lemma 2. Trace alternating arcs in
the local coordinates of each side. A closed physical circuit colours a nonempty
set of positions, avoids both extra starts and preserves colour across every pair.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {p i : ℕ} {f g t : ℕ → ℕ} {o : Bool}

/-- In ordinary ranks isolate 0 after reflecting the fixed label.
In residual ranks keep its entire zero block. -/
def opposite (p : ℕ) (o : Bool) (t : ℕ → ℕ) :=
  if o then isolate (t ∘ mirror p) else t ∘ mirror p

/-- The fixed partition used in S1 is noncrossing. -/
theorem NC.opposite (h : NC (range (p+1)) t) (o : Bool) :
    NC (range (p+1)) (Circle.opposite p o t) := by
  cases o
  · exact h.mirror
  · exact h.mirror.isolate

/-- Every colouring constant along the matching arcs with both extra
starts uncoloured is empty. P and Q use their respective local indices. -/
def Escape (p : ℕ) (f g : ℕ → ℕ) : Prop :=
  ∀ P Q : ℕ → Prop, ¬P 0 → ¬Q 0 →
    (∀ i ∈ range (p+1), P i ↔ Q (mirror p (f i))) →
    (∀ i ∈ range (p+1), Q i ↔ P (mirror p (g i))) →
    ∀ i ∈ range (p+1), ¬P i ∧ ¬Q i

/-- Exchanging the two grids exchanges the two colours. -/
theorem Escape.symm (h : Escape p f g) : Escape p g f :=
  fun P Q a b c d i hi => (h Q P b a d c i hi).symm

/-- **Complementarity excludes closed physical circuits.** At the
two halves of each point the colours first agree by the forest bound.
Each block then has a constant colour. The join is indiscrete and the
extra point is uncoloured. -/
theorem escape_of_complementary (hf : Double (range (p+1)) f) (hg : Double (range (p+1)) g)
    (hc : Complementary (range (p+1)) (opposite p o (blockName (range (p+1)) g))
      (blockName (range (p+1)) f)) : Escape p f g := by
  intro P Q zp zq left right
  let V := Q ∘ mirror p
  have eq : ∀ i ∈ range (p+1), P i ↔ V i := by
    apply hc.agree (hf.changes (Q := V) left)
    have r : Changes (range (p+1)) (blockName (range (p+1)) g) (V ∘ mirror p) (P ∘ mirror p) :=
      hg.changes fun i hi => by simpa [V,mirror_twice hi] using right i hi
    cases o
    · exact r.mirror
    · exact r.mirror.isolate (iff_of_false (by simpa [V]) zp)
  have il : Invariant (range (p+1)) (blockName (range (p+1)) f) P := by
    intro i j _ _ e
    exact blockName_eq.mp e P (fun u hu => (left u hu).trans (eq _ (hf.maps hu)).symm)
  have ir : Invariant (range (p+1)) (opposite p o (blockName (range (p+1)) g)) P := by
    intro i j hi hj e
    have er : blockName (range (p+1)) g (mirror p i) = blockName (range (p+1)) g (mirror p j) := by
      cases o
      · exact e
      · exact (isolate_eq.mp e).1
    have inv : ∀ u ∈ range (p+1), Q u ↔ Q (g u) := by
      intro u hu
      have a := eq _ (mirror_mem (hg.maps hu))
      exact (right u hu).trans (by simpa [V,mirror_twice (hg.maps hu)] using a)
    exact (eq i hi).trans ((blockName_eq.mp er Q inv).trans (eq j hj).symm)
  have no (i : ℕ) (hi : i ∈ range (p+1)) : ¬P i :=
    fun a => zp ((hc.2 P ir il i hi 0 (mem_range.mpr (by omega))).mp a)
  intro i hi
  refine ⟨no i hi,fun q => no _ (mirror_mem hi) ((eq _ (mirror_mem hi)).mpr ?_)⟩
  simpa [V,mirror_twice hi] using q

/-- The alternating traversal in local coordinates, including the
two extra starts at 0. -/
def hop (p : ℕ) (f g : ℕ → ℕ) (w : Bool × ℕ) :=
  (!w.1,mirror p ((if w.1 then g else f) w.2))

/-- If no nonempty colouring avoids the cuts, the number of steps
to the next cut decreases strictly at every physical start. -/
theorem Escape.height (h : Escape p f g) (hf : Double (range (p+1)) f)
    (hg : Double (range (p+1)) g) :
    ∃ d : Bool × ℕ → ℕ, ∀ s i, i ∈ range (p+1) → i ≠ 0 →
      d (hop p f g (s,i)) < d (s,i) := by
  classical
  let H := hop p f g
  let A := range (p+1)
  let B := (univ : Finset Bool) ×ˢ A
  have maps : Set.MapsTo H B B := by
    rintro ⟨s,i⟩ hi
    have hi' : i ∈ A := (mem_product.mp hi).2
    exact mem_product.mpr ⟨mem_univ _,mirror_mem (by cases s; exact hf.maps hi'; exact hg.maps hi')⟩
  have inj : Set.InjOn H B := by
    rintro ⟨s,i⟩ hi ⟨v,j⟩ hj e
    have hi' : i ∈ A := (mem_product.mp hi).2
    have hj' : j ∈ A := (mem_product.mp hj).2
    have es : s = v := by
      have h : (!s) = (!v) := (Prod.mk.inj e).1
      simpa using h
    subst v
    have twice := congrArg (mirror p) (Prod.mk.inj e).2
    cases s
    · change mirror p (mirror p (f i)) = mirror p (mirror p (f j)) at twice
      rw [mirror_twice (hf.maps hi'),mirror_twice (hf.maps hj')] at twice
      rw [hf.inj hi' hj' twice]
    · change mirror p (mirror p (g i)) = mirror p (mirror p (g j)) at twice
      rw [mirror_twice (hg.maps hi'),mirror_twice (hg.maps hj')] at twice
      rw [hg.inj hi' hj' twice]
  let U := B.filter fun z => ¬∃ n : ℕ, (H^[n] z).2 = 0
  have sub : U ⊆ B := filter_subset _ _
  have step : Set.MapsTo H U U := by
    intro z hz
    obtain ⟨hb,hn⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨maps hb,fun ⟨n,e⟩ => hn ⟨n+1,e⟩⟩
  have same (s : Bool) (i : ℕ) (hi : i ∈ A) : (s,i) ∈ U ↔ H (s,i) ∈ U := by
    refine ⟨fun hz => step hz,fun hz => ?_⟩
    obtain ⟨z,hu,e⟩ := surjOn_of_injOn_of_card_le H step (inj.mono (fun _ hu => sub hu))
      le_rfl hz
    exact inj (sub hu) (mem_product.mpr ⟨mem_univ _,hi⟩) e ▸ hu
  have zero (s : Bool) : (s,0) ∉ U := fun hz => (mem_filter.mp hz).2 ⟨0,rfl⟩
  have empty := h (fun i => (false,i) ∈ U) (fun i => (true,i) ∈ U)
    (zero false) (zero true) (same false) (same true)
  have hit (z : Bool × ℕ) : ∃ n : ℕ, z ∉ B ∨ (H^[n] z).2 = 0 := by
    obtain ⟨s,i⟩ := z
    by_contra! no
    have hb := (no 0).1
    have bad : (s,i) ∈ U := mem_filter.mpr ⟨hb,fun ⟨n,e⟩ => (no n).2 e⟩
    have hn := empty i (mem_product.mp hb).2
    cases s
    · exact hn.1 bad
    · exact hn.2 bad
  let d := fun z => Nat.find (hit z)
  refine ⟨d,?_⟩
  intro s i hi nz
  have hb : (s,i) ∈ B := mem_product.mpr ⟨mem_univ _,hi⟩
  have he : (H^[d (s,i)] (s,i)).2 = 0 := (Nat.find_spec (hit (s,i))).resolve_left (not_not.mpr hb)
  generalize d (s,i) = n at he ⊢
  cases n with
  | zero => exact (nz he).elim
  | succ n => exact Nat.lt_succ_of_le (Nat.find_min' (hit (H (s,i))) (.inr he))

end SymFun.HookRibbon.Circle
