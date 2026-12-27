import StanleyConj.HookRibbonConnectedCapRank
import Mathlib.Order.Interval.Finset.Nat

/-!
# Local submodularity of the physical interval tests

We prove the inequality of GPT Astra 6.3, unpublished
`bdd_circular_positroids.md` at `52e4bc7`, §2, Lemma 2, (3)–(4), directly
on the prefix counts of `bdd_circular_intervals.md` at `52e4bc7`, §1, (1).
No auxiliary partial matching is needed. For intervals of opposite types
the top prefix is contained in the complement of the right suffix of the
same grid. This proves (4) at every pair of thresholds.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {p k s v r w t u : ℕ} {c : Bool} {F : Bool → ℕ → ℕ → ℤ}

/-- Enlarging a prefix can only increase its contribution from
physical inputs strictly after s and at most r. -/
def PrefixCounts (F : Bool → ℕ → ℕ → ℤ) : Prop :=
  ∀ c s r n m, s ≤ r → n ≤ m → F c s n + F c r m ≤ F c s m + F c r n

/-- B tests the physical interval itself. A tests its complement. -/
def tested (p : ℕ) (c : Bool) (s v : ℕ) :=
  if c then Ioc s v else range (p+1) \ Ioc s v

/-- The bound on block count at threshold t. Subtract the deficit
from the physical length for B and from the rank k for A. -/
def capacity (p k : ℕ) (F : Bool → ℕ → ℕ → ℤ) (c : Bool) (s v t : ℕ) : ℤ :=
  (if c then (v : ℤ) - s else k) - ((p : ℤ) - s) +
    F c s (2*p-t) + F (!c) v t

/-- All threshold inequalities on physical intervals, including empty intervals, and
their complements. -/
def Caps (p k : ℕ) (F : Bool → ℕ → ℕ → ℤ) (I : Finset ℕ) (b : ℤ) : Prop :=
  ∃ c s v t, s ≤ v ∧ v ≤ p ∧ t ≤ p ∧ I = tested p c s v ∧ b = capacity p k F c s v t

/-- The interval (s,v] is a gap of the extended circle for v at most p. -/
theorem physical_gap (hv : v ≤ p) : Gap (range (p+1)) (Ioc s v) := by
  constructor
  · intro i hi
    rw [mem_Ioc] at hi
    exact mem_range.mpr (by omega)
  intro a b i ha hb _ ai ib
  rw [mem_Ioc] at *
  omega

/-- Every threshold inequality has a cyclic interval as its domain. -/
theorem caps_cyclic (p k : ℕ) (F : Bool → ℕ → ℕ → ℤ) :
    ∀ I b, Caps p k F I b → Cyclic (range (p+1)) I := by
  rintro _ _ ⟨c,s,v,t,_,hv,_,rfl,rfl⟩
  have g := physical_gap (s := s) hv
  cases c
  · exact ⟨sdiff_subset,.inr (by simp only [tested,Bool.false_eq_true,ite_false,Finset.sdiff_sdiff_eq_self g.1]; exact g)⟩
  · exact ⟨g.1,.inl g⟩

/-- Same-type intervals take the larger threshold on the physical
union and the smaller one on the physical intersection. -/
theorem PrefixCounts.across (h : PrefixCounts F) (sr : s ≤ r) (vw : v ≤ w)
    (p k t u : ℕ) (c : Bool) :
    capacity p k F c s w (max t u) + capacity p k F c r v (min t u) ≤
      capacity p k F c s v t + capacity p k F c r w u := by
  rcases le_total t u with e|e
  · rw [max_eq_right e,min_eq_left e]
    have := h c s r (2*p-u) (2*p-t) sr (by omega)
    unfold capacity
    split <;> omega
  · rw [max_eq_left e,min_eq_right e]
    have := h (!c) v w u t vw e
    unfold capacity
    split <;> omega

/-- When the B interval begins first, the two changes use disjoint
X positions in the overlap. -/
theorem PrefixCounts.mixed_left (h : PrefixCounts F) (rv : r ≤ v)
    (ht : t ≤ p) (hu : u ≤ p) (k s w : ℕ) :
    capacity p k F false v w u + capacity p k F true s r t ≤
      capacity p k F true s v t + capacity p k F false r w u := by
  have := h false r v t (2*p-u) rv (by omega)
  simp only [capacity,Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true]
  omega

/-- When the A interval begins first, use disjoint Y positions instead. -/
theorem PrefixCounts.mixed_right (h : PrefixCounts F) (sw : s ≤ w)
    (ht : t ≤ p) (hu : u ≤ p) (k r v : ℕ) :
    capacity p k F false r s u + capacity p k F true w v t ≤
      capacity p k F true s v t + capacity p k F false r w u := by
  have := h true s w u (2*p-t) sw (by omega)
  simp only [capacity,Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true]
  omega

/-- Two constraints can be replaced by constraints on their union
and intersection with no increase in total bound. -/
def UncrossPair (H : Finset ℕ → ℤ → Prop) (I J : Finset ℕ) (a b : ℤ) : Prop :=
  ∃ d e, H (I ∪ J) d ∧ H (I ∩ J) e ∧ d + e ≤ a + b

/-- Reverse the order of the two constraints. -/
theorem UncrossPair.symm {H : Finset ℕ → ℤ → Prop} {I J : Finset ℕ} {a b : ℤ}
    (h : UncrossPair H I J a b) : UncrossPair H J I b a := by
  rwa [UncrossPair,union_comm,inter_comm,add_comm b a]

/-- Nested constraints already have the required form. -/
theorem uncross_nested {H : Finset ℕ → ℤ → Prop} {I J : Finset ℕ} {a b : ℤ}
    (h : H I a) (g : H J b) (sub : I ⊆ J) : UncrossPair H I J a b :=
  ⟨b,a,by rwa [union_eq_right.mpr sub],by rwa [inter_eq_left.mpr sub],by omega⟩

end SymFun.HookRibbon.Circle
