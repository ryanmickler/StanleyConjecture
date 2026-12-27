import StanleyConj.HookRibbonInitialComparison
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Counting coordinate planes of largest dimension in an initial ideal

A coordinate plane is contained in the initial scheme if every
monomial supported on its coordinates is standard. For a degree-first
monomial order, suppose that no standard monomial uses more than `d`
variables. Each allowed plane of dimension `d` contributes exactly
`n.choose d` monomials of exact support through degree `n`. All other
supports together contribute at most a constant times `n.choose (d-1)`.

This estimate sharpens the single missing support estimate of
`HookRibbonInitialComparison` to count all missing top supports at once.
It will compare an initial scheme to a prescribed matching orbit
without a purity assumption.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset MvPolynomial Module
open scoped MonomialOrder

variable {E K : Type} [Field K] [DecidableEq E]

variable {m : MonomialOrder.{0,0} E} {I J : Ideal (MvPolynomial E K)} {S : Finset E}

/-- Every monomial on the coordinate plane `S` is standard. We test
all powers, even when the initial ideal is not known to be radical. -/
def StandardPlane (m : MonomialOrder.{0,0} E) (I : Ideal (MvPolynomial E K)) (S : Finset E) :
    Prop := ∀ f ∈ I, f ≠ 0 → ¬ (m.degree f).support ⊆ S

/-- The coordinate planes of an intersection are the union of the two
lists. A violating equation from each ideal gives a violating product
in their intersection. -/
theorem standardPlane_inf :
    StandardPlane m (I ⊓ J) S ↔ StandardPlane m I S ∨ StandardPlane m J S := by
  classical
  constructor
  · intro h
    by_contra! he
    obtain ⟨hi,hj⟩ := he
    unfold StandardPlane at hi hj
    push Not at hi hj
    obtain ⟨f,hf,hf0,hfs⟩ := hi
    obtain ⟨g,hg,hg0,hgs⟩ := hj
    apply h (f*g) ⟨I.mul_mem_right _ hf, J.mul_mem_left _ hg⟩ (mul_ne_zero hf0 hg0)
    rw [m.degree_mul hf0 hg0, Finsupp.support_add_eq_union]
    exact union_subset hfs hgs
  · rintro (h | h) f hf
    · exact h f hf.1
    · exact h f hf.2

variable [Fintype E]

open Classical in
/-- Coordinate planes of the specified dimension in the initial
scheme. Smaller components are not required to extend to such a plane. -/
def standardPlanes (m : MonomialOrder.{0,0} E) (I : Ideal (MvPolynomial E K)) (d : ℕ) :
    Finset (Finset E) := univ.filter fun S => S.card = d ∧ StandardPlane m I S

omit [DecidableEq E] in
/-- The two conditions for membership in the list of planes. -/
theorem mem_standardPlanes {d : ℕ} :
    S ∈ standardPlanes m I d ↔ S.card = d ∧ StandardPlane m I S := by
  classical
  simp [standardPlanes]

/-- Taking the union of the two plane sets counts a shared plane only
once. -/
theorem standardPlanes_inf (m : MonomialOrder.{0,0} E)
    (I J : Ideal (MvPolynomial E K)) (d : ℕ) :
    standardPlanes m (I ⊓ J) d = standardPlanes m I d ∪ standardPlanes m J d := by
  ext S
  simp only [mem_union, mem_standardPlanes, standardPlane_inf, and_or_left]

/-- Standard monomials with precisely the indicated support. -/
def standardOn (m : MonomialOrder.{0,0} E) (I : Ideal (MvPolynomial E K))
    (S : Finset E) (n : ℕ) : Finset (E →₀ ℕ) :=
  (standardBall m (I.restrictScalars K) n).filter (fun e => e.support = S)

/-- Separating the standard monomials by support computes the filtered
Hilbert function. -/
theorem DegreeFirst.sum_standardOn (hm : DegreeFirst m) (I : Ideal (MvPolynomial E K)) (n : ℕ) :
    filteredHilbert (I.restrictScalars K) n = ∑ S, (standardOn m I S n).card := by
  classical
  rw [hm.filteredHilbert_eq]
  exact card_eq_sum_card_fiberwise (f := Finsupp.support) (fun _ _ => mem_univ _)

/-- Exact-support monomials are a universal bound on the standard
ones. -/
theorem standardOn_subset (m : MonomialOrder.{0,0} E) (I : Ideal (MvPolynomial E K))
    (S : Finset E) (n : ℕ) : standardOn m I S n ⊆ exactSupportBall S n := by
  intro e he
  obtain ⟨hb,hs⟩ := mem_filter.mp he
  exact mem_exactSupportBall.mpr ⟨(mem_standardBall.mp hb).1,hs⟩

/-- Every plane contributes the full binomial count on its support. -/
theorem StandardPlane.card_standardOn (h : StandardPlane m I S) (n : ℕ) :
    (standardOn m I S n).card = n.choose S.card := by
  rw [← card_exactSupportBall]
  apply congrArg Finset.card
  apply Subset.antisymm (standardOn_subset _ _ _ _)
  intro e he
  obtain ⟨hb,hs⟩ := mem_exactSupportBall.mp he
  refine mem_filter.mpr ⟨mem_standardBall.mpr ⟨hb, ?_⟩, hs⟩
  rintro ⟨f,hf,hn,rfl⟩
  exact h f hf hn hs.le

/-- For a missing plane of positive dimension, all multiples of one
forbidden monomial are excluded. The resulting count is bounded by a
fixed multiple of the binomial in one lower dimension. -/
theorem standardOn_missing {r : ℕ} (hs : S.card = r+1) (h : ¬ StandardPlane m I S) :
    ∃ k : ℕ, ∀ n, (standardOn m I S n).card ≤ k * n.choose r := by
  classical
  unfold StandardPlane at h
  push Not at h
  obtain ⟨f,hf,hf0,hsub⟩ := h
  let d := m.degree f
  refine ⟨d.degree, fun n => ?_⟩
  have loss : (standardOn m I S n).card + (n-d.degree).choose (r+1) ≤ n.choose (r+1) := by
    by_cases hb : d.degree ≤ n
    · let t := (exactSupportBall S (n-d.degree)).image (fun e => e+d)
      have ht : t ⊆ exactSupportBall S n := by
        intro e he
        obtain ⟨e,hpre,rfl⟩ := mem_image.mp he
        obtain ⟨h₁,h₂⟩ := mem_exactSupportBall.mp hpre
        refine mem_exactSupportBall.mpr ⟨by rw [map_add]; omega, ?_⟩
        rw [Finsupp.support_add_eq_union, h₂, union_eq_left.mpr hsub]
      have hd : Disjoint (standardOn m I S n) t := by
        refine disjoint_left.mpr fun e he ht => ?_
        obtain ⟨e,_,rfl⟩ := mem_image.mp ht
        have hm : monomial e (1 : K) ≠ 0 := by simp
        apply (mem_standardBall.mp (mem_filter.mp he).1).2
        refine ⟨monomial e 1 * f, I.mul_mem_left _ hf, mul_ne_zero hm hf0, ?_⟩
        simp [m.degree_mul hm hf0, m.degree_monomial, d]
      have hi := card_le_card (union_subset (standardOn_subset m I S n) ht)
      rw [card_union_of_disjoint hd, show t.card = _ from
        card_image_of_injective _ (add_left_injective d), card_exactSupportBall,
        card_exactSupportBall, hs] at hi
      exact hi
    · have hi := card_le_card (standardOn_subset m I S n)
      rw [card_exactSupportBall, hs] at hi
      simpa [Nat.sub_eq_zero_of_le (le_of_not_ge hb)] using hi
  have := choose_shift_bound n d.degree r
  omega

/-- Summing the disjoint exact supports of the standard planes gives
a lower bound at every cutoff. -/
theorem DegreeFirst.planes_lower (hm : DegreeFirst m)
    (I : Ideal (MvPolynomial E K)) (d n : ℕ) :
    (standardPlanes m I d).card * n.choose d ≤ filteredHilbert (I.restrictScalars K) n := by
  classical
  rw [hm.sum_standardOn, ← Nat.nsmul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset (s := standardPlanes m I d) (subset_univ _))
  apply sum_le_sum
  intro S hS
  obtain ⟨hd,h⟩ := mem_standardPlanes.mp hS
  rw [h.card_standardOn, hd]

/-- Every standard exponent has support of size at most `d`.
This holds when a squarefree monomial ideal imposing the size bound
is contained in the initial ideal. -/
def SupportBound (m : MonomialOrder.{0,0} E) (I : Ideal (MvPolynomial E K)) (d : ℕ) :
    Prop := ∀ e : E →₀ ℕ, d < e.support.card → ∃ f ∈ I, f ≠ 0 ∧ m.degree f = e

/-- For a degree-first order with a support bound, all errors in
counting by full coordinate planes have growth in one lower dimension.
The constant can depend on the ideal and the order. -/
theorem DegreeFirst.planes_upper (hm : DegreeFirst m) {r : ℕ} (h : SupportBound m I (r+1)) :
    ∃ C : ℕ, ∀ n ≥ 2*r, filteredHilbert (I.restrictScalars K) n ≤
      (standardPlanes m I (r+1)).card * n.choose (r+1) + C * n.choose r := by
  classical
  let P := standardPlanes m I (r+1)
  have pointwise (S : Finset E) : ∃ k : ℕ, ∀ n ≥ 2*r, (standardOn m I S n).card ≤
      (if S ∈ P then n.choose (r+1) else 0) + k * n.choose r := by
    by_cases hs : S ∈ P
    · obtain ⟨hd,hp⟩ := mem_standardPlanes.mp hs
      exact ⟨0, fun n _ => by rw [hp.card_standardOn, hd, ite_eq_left hs]; simp⟩
    rcases lt_trichotomy S.card (r+1) with hl | he | hg
    · refine ⟨1, fun n hn => ?_⟩
      rw [ite_eq_right hs, zero_add, one_mul]
      apply (card_le_card (standardOn_subset m I S n)).trans
      rw [card_exactSupportBall]
      exact choose_le_of_small_card (by omega) hn
    · obtain ⟨k,hk⟩ := standardOn_missing (I := I) (m := m) he
        (fun hp => hs (mem_standardPlanes.mpr ⟨he,hp⟩))
      exact ⟨k, fun n _ => by simpa only [ite_eq_right hs, zero_add] using hk n⟩
    · refine ⟨0, fun n _ => ?_⟩
      have hem : standardOn m I S n = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he,hS⟩ := mem_filter.mp he
        exact (mem_standardBall.mp he).2 (h e (by rw [hS]; exact hg))
      simp [hem]
  choose k hk using pointwise
  refine ⟨∑ S, k S, fun n hn => ?_⟩
  rw [hm.sum_standardOn]
  apply le_trans (sum_le_sum (s := univ) fun S _ => hk S n hn)
  rw [sum_add_distrib, ← sum_filter, sum_const, ← sum_mul, Nat.nsmul_eq_mul,
    show univ.filter (fun S => S ∈ P) = P by ext; simp]

end SymFun.HookRibbon.Circular
