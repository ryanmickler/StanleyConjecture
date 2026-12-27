import StanleyConj.HookRibbonConnectedGridPrevious

/-!
# The joined permutation specified by a partition

For the sufficiency in GPT Astra 6.3, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, §4, Lemma 6, use the reversed
second frontier. On the extended inputs this sends X to its predecessor
Y. All other blanks have their fixed partners. The case a = p has no
actual extra input, as allowed by `residual_tour.md` at `2253b1a`, §1.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular Circular.Tours Equiv

variable {p a i j : ℕ} {x f : ℕ → ℕ} {E : Perm ℕ}

/-- Specification of the joined permutation on all three parts of
the frontier, using the local predecessor map f. -/
structure Diagram (p a : ℕ) (f : ℕ → ℕ) (E : Perm ℕ) : Prop where
  /-- The permutation is extended by the identity. -/
  outside : ∀ i, 2*p ≤ i → E i = i
  /-- Fixed blanks are joined in the prescribed order. -/
  fixed : ∀ i < p, i ≠ a → E i = p+i
  /-- On a real extended input the Y index is read backwards. -/
  read : ∀ i, onLine p a i → p-E i = f (i+1-p)

/-- For a noncrossing partition of the required rank the matching
fits the frontier. When a = p the partition is discrete, so X₀ Y₀
can be left out. -/
theorem exists_diagram (nc : NC (range (p+1)) x) (cnt : count x (range (p+1)) = a+1)
    (le : a ≤ p) : ∃ E, Diagram p a (previous (range (p+1)) x) E := by
  let f := previous (range (p+1)) x
  have dbl : Double (range (p+1)) f := nc.double
  let val := fun i => if f (i+1-p) = 0 then p+a else p-f (i+1-p)
  have info (i : ℕ) (hi : onLine p a i) :
      val i < 2*p ∧ p-val i = f (i+1-p) ∧ (val i < p ∨ val i = p+a) := by
    have m : i+1-p ∈ range (p+1) := mem_range.mpr (by have := hi.1; omega)
    have bd := mem_range.mp (dbl.maps m)
    have full (h : a = p) : f (i+1-p) ≠ 0 := by
      have inj : Set.InjOn x (range (p+1)) :=
        card_image_iff.mp (by rw [card_range]; exact cnt.trans (by omega))
      have e := inj m (dbl.maps m) (previous_spec x m).2.1
      change i+1-p = f (i+1-p) at e
      unfold onLine at hi
      omega
    unfold val
    split <;> omega
  let out := fun i => if 2*p ≤ i then i else if i < p ∧ i ≠ a then p+i else val i
  have fix (i : ℕ) (h : 2*p ≤ i) : out i = i := ite_eq_left h
  have reg (i : ℕ) (hi : i < p ∧ i ≠ a) : out i = p+i := by
    simp [out,hi,show i < 2*p by omega]
  have other (i : ℕ) (hi : onLine p a i) : out i = val i := by
    simp only [out,ite_eq_right hi.1.not_ge,ite_eq_right
      (show ¬(i < p ∧ i ≠ a) from fun e => e.2 (hi.2 e.1))]
  have maps : Set.MapsTo out (range (2*p)) (range (2*p)) := by
    intro i m
    have lt := mem_range.mp m
    apply mem_range.mpr
    by_cases h : i < p ∧ i ≠ a
    · rw [reg i h]; omega
    have l : onLine p a i := ⟨lt,by omega⟩
    rw [other i l]
    exact (info i l).1
  have inj : Set.InjOn out (range (2*p)) := by
    intro i hi j hj e
    have li := mem_range.mp hi
    have lj := mem_range.mp hj
    by_cases fi : i < p ∧ i ≠ a
    · rw [reg _ fi] at e
      by_cases fj : j < p ∧ j ≠ a
      · rw [reg _ fj] at e; omega
      have l : onLine p a j := ⟨lj,by omega⟩
      rw [other _ l] at e
      have := (info _ l).2.2
      omega
    have l : onLine p a i := ⟨li,by omega⟩
    rw [other _ l] at e
    have info₁ := info i l
    by_cases fj : j < p ∧ j ≠ a
    · rw [reg _ fj] at e; omega
    have r : onLine p a j := ⟨lj,by omega⟩
    rw [other _ r] at e
    have info₂ := info j r
    have eq := dbl.inj (mem_range.mpr (show i+1-p < p+1 by omega))
      (mem_range.mpr (show j+1-p < p+1 by omega)) (by omega)
    omega
  have bij : Function.Bijective out := by
    constructor
    · intro i j eq
      by_cases a₁ : i < 2*p
      · have m := mem_range.mpr a₁
        by_cases a₂ : j < 2*p
        · exact inj m (mem_range.mpr a₂) eq
        have := mem_range.mp (maps m)
        rw [fix j (by omega)] at eq
        omega
      rw [fix _ (by omega)] at eq
      by_cases a₂ : j < 2*p
      · have := mem_range.mp (maps (mem_range.mpr a₂))
        omega
      rw [fix j (by omega)] at eq
      exact eq
    · intro i
      by_cases hi : i < 2*p
      · obtain ⟨j,_,e⟩ := surjOn_of_injOn_of_card_le out maps inj le_rfl (mem_range.mpr hi)
        exact ⟨j,e⟩
      exact ⟨i,fix _ (by omega)⟩
  refine ⟨Equiv.ofBijective out bij,fix,fun i hi ne => reg i ⟨hi,ne⟩,?_⟩
  intro i hi
  change p-out i = _
  rw [other i hi]
  exact (info i hi).2.1

/-- A doubled matching on the circle has no interleaving on the
actual extended grid inputs. -/
theorem Diagram.planar (h : Diagram p a f E) (dbl : Double (range (p+1)) f)
    (hi : onLine p a i) (hj : onLine p a j) (ne : i ≠ j) :
    uncrossed (Xcoord p i) (Ycoord p (E i)) (Xcoord p j) (Ycoord p (E j)) := by
  have mi := mem_range.mpr (show i+1-p < p+1 by have := hi.1; omega)
  have mj := mem_range.mpr (show j+1-p < p+1 by have := hj.1; omega)
  have gap := dbl.cut mi mj
  have diff : i+1-p ≠ j+1-p := by unfold onLine at *; omega
  have diff' := dbl.inj.ne mi mj diff
  unfold uncrossed insideArc Xcoord Ycoord
  rw [h.read _ hi,h.read _ hj]
  omega

/-- The ordinary zero test prevents pairing the two extras. -/
theorem Diagram.extra (h : Diagram p a (previous (range (p+1)) x) E)
    (ha : a < p) (z : ZeroTest p true x) : E a ≠ p+a := by
  obtain ⟨i,hi,ne,e⟩ := z rfl
  have pred := previous_spec x (mem_range.mpr (show 0 < p+1 by omega))
  have le := ((pred.2.2 i hi e).2 (Nat.zero_le _)).2
  have m := h.read a ⟨by omega,fun _ => rfl⟩
  rw [show a+1-p = 0 by omega] at m
  omega

end SymFun.HookRibbon.Circle
