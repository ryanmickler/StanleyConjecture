import StanleyConj.HookRibbonPrefixSignatureBinet
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Selecting the extreme intermediate indices

For §3 of `prefix_count.md` at `6ea539c`, a single positive score
selects the first l diagonal variables for A and the last l for B.
The masks ensure that the two prescriptions have disjoint domains.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixSignature

open Finset Geo MvPolynomial Matrix

variable {n l a b : ℕ}

/-- Index from the beginning for a positive minor and from the
end for a negative minor. -/
def index (t : Bool) (z : Fin n) := if t then z.rev else z

/-- Reversing twice restores the original index. -/
theorem index_index (t : Bool) (z : Fin n) : index t (index t z) = z := by
  cases t <;> simp [index]

/-- Diagonal score on the actual parameter variables. -/
def score (a b : ℕ) : Param (a+b+1) → ℕ
  | .inr z => if z.val < a then a+b+1-z.val else z.val+1
  | .inl _ => 0

/-- In each allowed block the diagonal score decreases strictly
with the corresponding local index. -/
theorem score_eq (t : Bool) (z : Fin (a+b+1))
    (h : (index t z).val < if t then b else a) :
    score a b (.inr z) = a+b+1-(index t z).val := by
  cases t <;> simp only [score,index,Fin.val_rev,Bool.false_eq_true,↓reduceIte] at h ⊢ <;>
    split <;> omega

/-- The preferred l intermediate indices in the local order. -/
def pick (t : Bool) (h : l ≤ n) (i : Fin l) : Fin n := index t (i.castLE h)

/-- The preferred indices are distinct. -/
theorem pick_injective (t : Bool) (h : l ≤ n) : Function.Injective (pick t h) := by
  intro i j e
  have eq := congrArg (index t) e
  rw [pick,pick,index_index,index_index] at eq
  exact Fin.ext (congrArg (@Fin.val n) eq)

/-- The preferred subset as an index in the Cauchy–Binet expansion. -/
def best (t : Bool) (h : l ≤ n) : Choices n l :=
  ⟨univ.image (pick t h),mem_powersetCard.mpr ⟨subset_univ _,by
    rw [card_image_of_injective _ (pick_injective t h),card_univ,Fintype.card_fin]⟩⟩

/-- The preferred subset is the initial segment in the local indexing. -/
theorem mem_best (t : Bool) (h : l ≤ n) (z : Fin n) :
    z ∈ (best t h).val ↔ (index t z).val < l := by
  change z ∈ univ.image _ ↔ _
  rw [mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    rw [pick,index_index]
    exact i.isLt
  · intro hz
    refine ⟨⟨_,hz⟩,mem_univ _,?_⟩
    exact index_index t z

/-- All indices in a term with nonzero diagonal variables respect
the local rank mask. -/
def Allowed (a b : ℕ) (t : Bool) (D : Choices (a+b+1) l) :=
  ∀ z ∈ D.val, (index t z).val < if t then b else a

/-- The preferred term lies within the rank mask. -/
theorem allowed_best (t : Bool) (h : l ≤ a+b+1) (hr : l ≤ if t then b else a) :
    Allowed a b t (best t h) :=
  fun z hz => ((mem_best t h z).mp hz).trans_le hr

/-- Strict comparison of equal-size subsets separated by a threshold.
The common indices make equal contributions. -/
theorem strict_sum {α : Type} [DecidableEq α] (w : α → ℕ) (D U : Finset α)
    (card : D.card = U.card) (ne : D ≠ U) (c : ℕ)
    (lo : ∀ z ∈ D, z ∉ U → w z < c) (hi : ∀ z ∈ U, c ≤ w z) :
    ∑ z ∈ D, w z < ∑ z ∈ U, w z := by
  let I := D ∩ U
  have dl : I ⊆ D := inter_subset_left
  have ul : I ⊆ U := inter_subset_right
  have sn : (D \ I).Nonempty := by
    by_contra! e
    have sub : D ⊆ I := sdiff_eq_empty_iff_subset.mp e
    exact ne (eq_of_subset_of_card_le (sub.trans ul) card.ge)
  have x : ∑ z ∈ D \ I, w z < ∑ z ∈ D \ I, c := by
    apply sum_lt_sum_of_nonempty sn
    intro z hz
    obtain ⟨hz,notin⟩ := mem_sdiff.mp hz
    exact lo z hz fun hu => notin (mem_inter.mpr ⟨hz,hu⟩)
  have y : ∑ z ∈ U \ I, c ≤ ∑ z ∈ U \ I, w z :=
    sum_le_sum fun z hz => hi z (mem_sdiff.mp hz).1
  rw [sum_const,card_sdiff_of_subset dl,card] at x
  rw [sum_const,card_sdiff_of_subset ul] at y
  rw [← sum_sdiff dl,← sum_sdiff ul]
  exact Nat.add_lt_add_right (x.trans_le y) _

/-- Unique maximality of the chosen diagonal score among all terms
meeting the rank mask. -/
theorem score_lt_best {t : Bool} {D : Choices (a+b+1) l} (hd : Allowed a b t D)
    (h : l ≤ a+b+1) (hr : l ≤ if t then b else a) (ne : D ≠ best t h) :
    ∑ z ∈ D.val, score a b (.inr z) < ∑ z ∈ (best t h).val, score a b (.inr z) := by
  apply strict_sum (fun z => score a b (.inr z)) _ _
    ((mem_powersetCard.mp D.property).2.trans (mem_powersetCard.mp (best t h).property).2.symm)
    (fun e => ne (Subtype.ext e)) (a+b+2-l)
  · intro z hz bad
    rw [mem_best] at bad
    rw [score_eq t z (hd z hz)]
    omega
  · intro z hz
    rw [score_eq t z (allowed_best t h hr z hz)]
    rw [mem_best] at hz
    omega

/-- Summing over the chosen enumeration counts each index once. -/
theorem sum_minorIndex {M : Type} [AddCommMonoid M] (D : Choices n l) (f : Fin n → M) :
    ∑ i, f (minorIndex D i) = ∑ z ∈ D.val, f z := by
  let e : Fin l ≃ ↥D.val := (equivFinOfCardEq (mem_powersetCard.mp D.property).2).symm
  exact (Equiv.sum_comp e (fun z => f z.val)).trans (Finset.sum_attach _ _)

/-- A determinant of entries of zero diagonal score is homogeneous
of score zero, including when it vanishes. -/
theorem det_zero_score (A : Matrix (Fin l) (Fin l) (MvPolynomial (Param (a+b+1)) ℂ))
    (h : ∀ i j, IsWeightedHomogeneous (score a b) (A i j) 0) :
    IsWeightedHomogeneous (score a b) A.det 0 := by
  rw [det_apply']
  apply IsWeightedHomogeneous.sum
  intro σ _
  rw [← map_intCast (C : ℂ →+* MvPolynomial (Param (a+b+1)) ℂ)]
  apply IsWeightedHomogeneous.C_mul
  simpa using IsWeightedHomogeneous.prod univ (fun i => A (σ i) i)
    (fun _ => 0) (fun i _ => h _ _)

/-- The generic matrices and their transposed adjugates are free of
diagonal variables. -/
theorem factor_zero_score (t side : Bool) (i j : Fin (a+b+1)) :
    IsWeightedHomogeneous (score a b) (factor (a+b+1) t side i j) 0 := by
  have hx (i j : Fin (a+b+1)) :
      IsWeightedHomogeneous (score a b) (generic (a+b+1) side i j) 0 :=
    isWeightedHomogeneous_X ℂ (score a b) (.inl (side,i,j))
  cases t
  · exact hx i j
  simp only [factor,↓reduceIte,transpose_apply,adjugate_apply]
  apply det_zero_score
  intro r c
  by_cases e : r = i
  · subst r
    rw [updateRow_self,Pi.single_apply]
    split
    · exact isWeightedHomogeneous_one _ _
    · exact isWeightedHomogeneous_zero _ _ _
  rw [updateRow_ne e]
  exact hx _ _

/-- Every monomial in one Cauchy–Binet term has the score of its
intermediate subset. This statement includes zero summands. -/
theorem summand_score (t : Bool) (r s : Fin l ↪o Fin (a+b+1)) (D : Choices (a+b+1) l) :
    IsWeightedHomogeneous (score a b) (summand (a := a) (b := b) t r s D)
      (∑ z ∈ D.val, score a b (.inr z)) := by
  have hw (i : Fin l) : IsWeightedHomogeneous (score a b) (middle a b t (minorIndex D i))
      (score a b (.inr (minorIndex D i))) := by
    rw [middle,mask]
    split_ifs <;> first
      | exact isWeightedHomogeneous_X ℂ (score a b) (.inr (minorIndex D i))
      | exact isWeightedHomogeneous_zero _ _ _
  have p := IsWeightedHomogeneous.prod univ (fun i => middle a b t (minorIndex D i))
    (fun i => score a b (.inr (minorIndex D i))) (fun i _ => hw i)
  have x := det_zero_score (a := a) (b := b)
    (Matrix.of fun i j => factor (a+b+1) t false (r i) (minorIndex D j))
    (fun _ _ => factor_zero_score _ _ _ _)
  have y := det_zero_score (a := a) (b := b)
    (Matrix.of fun i j => factor (a+b+1) t true (s i) (minorIndex D j))
    (fun _ _ => factor_zero_score _ _ _ _)
  rw [← sum_minorIndex D (fun z => score a b (.inr z))]
  simpa only [add_zero,summand] using (p.mul x).mul y

open scoped MonomialOrder

/-- An order respecting strict improvement of the diagonal parameter score. -/
def PrefersScore (a b : ℕ) (m : MonomialOrder.{0,0} (Param (a+b+1))) :=
  ∀ d e, Finsupp.weight (score a b) d < Finsupp.weight (score a b) e → d ≺[m] e

/-- In a finite sum a term strictly above all nonzero competitors
determines the degree and cannot cancel. -/
theorem unique_term {E ι : Type} (m : MonomialOrder.{0,0} E)
    (s : Finset ι) (f : ι → MvPolynomial E ℂ) (x : ι) (hx : x ∈ s) (nz : f x ≠ 0)
    (lt : ∀ y ∈ s, y ≠ x → f y ≠ 0 → m.degree (f y) ≺[m] m.degree (f x)) :
    (∑ y ∈ s, f y) ≠ 0 ∧ m.degree (∑ y ∈ s, f y) = m.degree (f x) := by
  classical
  have leading : m.degree (f x) ∈ (∑ y ∈ s, f y).support := by
    rw [mem_support_iff,coeff_sum,sum_eq_single x]
    · exact m.coeff_degree_ne_zero_iff.mpr nz
    · intro y hy ne
      by_cases h : f y = 0
      · rw [h,coeff_zero]
      exact m.coeff_eq_zero_of_lt (lt y hy ne h)
    · exact fun h => (h hx).elim
  refine ⟨fun e => by rw [e] at leading; simp at leading,m.toSyn.injective ?_⟩
  apply le_antisymm _ (m.le_degree leading)
  apply m.degree_sum_le.trans
  apply Finset.sup_le
  intro y hy
  by_cases h : f y = 0
  · rw [h,m.degree_zero,map_zero,← m.bot_eq_zero]
    exact bot_le
  by_cases e : y = x
  · rw [e]
  exact (lt y hy e h).le

/-- **Selection for the full Cauchy–Binet sum.** Only the two flag
determinants of the preferred term need to be evaluated. -/
theorem degree_best {m : MonomialOrder.{0,0} (Param (a+b+1))}
    (hm : PrefersScore a b m) (t : Bool) (h : l ≤ a+b+1) (hr : l ≤ if t then b else a)
    (r s : Fin l ↪o Fin (a+b+1))
    (nz : summand (a := a) (b := b) t r s (best t h) ≠ 0) :
    pullback a b (minor t r s) ≠ 0 ∧
      m.degree (pullback a b (minor t r s)) = m.degree (summand t r s (best t h)) := by
  rw [pullback_minor_sum]
  apply unique_term m _ _ _ (mem_univ _) nz
  intro D _ ne hx
  have allowed : Allowed a b t D := by
    intro z hz
    exact lt_of_not_ge fun e => hx (summand_zero t r s D z hz e)
  apply hm
  rw [summand_score t r s D (m.coeff_degree_ne_zero_iff.mpr hx),
    summand_score t r s (best t h) (m.coeff_degree_ne_zero_iff.mpr nz)]
  exact score_lt_best allowed h hr ne

end SymFun.HookRibbon.Circular.PrefixSignature
