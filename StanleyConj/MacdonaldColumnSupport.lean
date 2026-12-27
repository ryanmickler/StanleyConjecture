import StanleyConj.MacdonaldColumnBlock
import StanleyConj.MacdonaldColumnTotal

/-!
# The allowed first-column assignments for a Macdonald coefficient

We prove the length bound in `column_lowering.md`, 16 December 2026, §2, Theorem 2 (6).
Expand a monic polynomial into products of at most its height many one-row functions by
`MacdonaldFlow.horizontal_expansion`. By the product rule and `lower_row`, each factor can
account for at most one letter. The vanishing takes place already in the alphabet field.

When the output height is the sum of the input heights, just one
assignment remains. Its expansion and value then follow from the sum,
without a general regularity theorem for each assignment.
-/

noncomputable section
open Finset MvPolynomial YoungDiagram MacdonaldFlow
namespace SymFun.ColumnSplit

variable {n : ℕ} {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- Composing simultaneous shifts on disjoint blocks shifts their union. -/
theorem shift_disjoint {I J : Finset (Fin n)} (h : Disjoint J I) (f : Alphabet n) :
    shiftOp macQ I (shiftOp macQ J f) = shiftOp macQ (J ∪ I) f :=
  IsFractionRing.injective (Alphabet n) (Localized n) (shift_union h f).symm

/-- The shift on the empty set fixes every alphabet polynomial. -/
theorem empty_shift (f : Alphabet n) : shiftOp macQ ∅ f = f := by
  have hu : shiftOp macQ (∅ : Finset (Fin n)) = AlgHom.id QQt (Alphabet n) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shiftOp_X]
  rw [hu,AlgHom.id_apply]

/-- A product of r one-row functions vanishes under lowering on more
than r letters. In each product-rule summand the last block assigned
to a single factor has size at most one or gives zero. -/
theorem lower_horizontal {B J : Finset (Fin n)} (hd : Disjoint J B)
    (w : List ℕ) (hw : w.length < B.card) :
    lower B (shiftOp macQ J (toPoly n (horizontal w))) = 0 := by
  induction w generalizing B J with
  | nil =>
    rw [show horizontal [] = 1 by simp [horizontal],map_one,map_one,lower_one hw]
  | cons r w ih =>
    have he : horizontal (r::w) = gFun macQ macT r * horizontal w := by
      simp [horizontal]
    rw [he,map_mul,map_mul,lower_mul]
    refine sum_eq_zero fun I hi => ?_
    have hb := mem_powerset.mp hi
    by_cases hl : w.length < I.card
    · rw [ih (hd.mono_right hb) hl,mul_zero]
    have hx : 1 < (B \ I).card := by
      rw [card_sdiff_of_subset hb]
      rw [List.length_cons] at hw
      omega
    have hs : Disjoint (J ∪ I) (B \ I) := disjoint_union_left.mpr
      ⟨hd.mono_right sdiff_subset,Finset.disjoint_left.mpr (fun _ hi hh => (mem_sdiff.mp hh).2 hi)⟩
    rw [shift_disjoint (hd.mono_right hb),lower_row hs hx,mul_zero,zero_mul]

/-- Lowering a finite sum lowers its terms separately. -/
theorem lower_sum {ι : Type*} (B : Finset (Fin n)) (s : Finset ι) (f : ι → Alphabet n) :
    lower B (∑ i ∈ s, f i) = ∑ i ∈ s, lower B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lower]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,lower_add,ih]

/-- The block vanishing for a general integral form, allowing any
simultaneous shift on letters outside the block. -/
theorem lower_block_zero (hp : IsMacdonaldP macQ macT P)
    {B J : Finset (Fin n)} (hd : Disjoint J B) (h : μ.length < B.card) :
    lower B (shiftOp macQ J (toPoly n (macJ macQ macT P μ))) = 0 := by
  rw [macJ,horizontal_expansion hp μ (R := μ.size) (s := μ.length) le_rfl le_rfl,
    map_smul,map_smul,lower_smul,map_sum,map_sum,lower_sum]
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun κ hk => ?_
  have hw : κ.rowLens.length < B.card := by
    rw [length_rowLens]
    exact lt_of_le_of_lt (mem_words.mp hk).2 h
  rw [map_smul,map_smul,lower_smul,lower_horizontal hd _ hw,mul_zero]

/-- The jth rational expression is zero unless both diagrams fit and
the block sizes fit their respective inputs. This includes j > n. -/
theorem split_zero_outside (hp : IsMacdonaldP macQ macT P)
    {j : ℕ} (h : j ∉ indices μ ν lam) :
    split (toPoly lam.length (macJ macQ macT P μ))
      (toPoly lam.length (macJ macQ macT P ν)) j = 0 := by
  by_cases hμ : μ.length ≤ lam.length
  · by_cases hν : ν.length ≤ lam.length
    · rw [indices,ite_eq_left (And.intro hμ hν),mem_Icc] at h
      refine sum_eq_zero fun J hJ => ?_
      have he := (mem_powersetCard.mp hJ).2
      by_cases hj : ν.length < J.card
      · have hz := lower_block_zero hp (J := ∅) (disjoint_empty_left _) hj
        rw [empty_shift] at hz
        rw [hz,mul_zero]
      have hc : μ.length < Jᶜ.card := by
        rw [card_compl,Fintype.card_fin]
        omega
      rw [lower_block_zero hp disjoint_compl_right hc,mul_zero,zero_mul]
    simp [split,lower,macJ,macdonald1995_vi_eq_4_10_p_eq_zero_few_variables hp (not_le.mp hν)]
  simp [split,lower,macJ,macdonald1995_vi_eq_4_10_p_eq_zero_few_variables hp (not_le.mp hμ)]

/-- Outside the length interval, zero has the required finite expansion
for every triple. -/
theorem coefficient_zero_outside (hp : IsMacdonaldP macQ macT P)
    {j : ℕ} (h : j ∉ indices μ ν lam) : IsCoefficient P μ ν lam j 0 := by
  refine ⟨0,?_,by simp [macForm,diagForm]⟩
  rw [map_zero,map_zero,split_zero_outside hp h]

/-- The length interval is a subset of the available alphabet indices. -/
theorem indices_subset (μ ν lam : YoungDiagram) :
    indices μ ν lam ⊆ range (lam.length+1) := by
  intro j hj
  unfold indices at hj
  split at hj
  · rw [mem_Icc] at hj
    rw [mem_range]
    omega
  · simp at hj

/-- Summing only over the admissible interval gives a finite expansion
with value G_T, even when the interval is empty. -/
theorem value_indices (hp : IsMacdonaldP macQ macT P) (μ ν lam : YoungDiagram) :
    HasValue P lam (∑ j ∈ indices μ ν lam, split
        (toPoly lam.length (macJ macQ macT P μ)) (toPoly lam.length (macJ macQ macT P ν)) j)
      (macPair macQ macT P μ ν lam) := by
  rw [sum_subset (indices_subset μ ν lam) (fun _ _ hj => split_zero_outside hp hj)]
  exact value_sum_split hp μ ν lam

/-- Equation (6) on the sharp length interval. Only the expansions on
that interval are needed as input. -/
theorem sum_indices (hp : IsMacdonaldP macQ macT P) {a : ℕ → QQt}
    (h : ∀ j ∈ indices μ ν lam, IsCoefficient P μ ν lam j (a j)) :
    ∑ j ∈ indices μ ν lam, a j = macPair macQ macT P μ ν lam := by
  apply HasValue.unique hp _ (value_indices hp μ ν lam)
  exact HasValue.sum _ h

/-- When heights add, every letter allowed for the second input must
be assigned to it. -/
theorem indices_of_length_add (hl : μ.length + ν.length = lam.length) :
    indices μ ν lam = {ν.length} := by
  rw [indices,ite_eq_left (by omega),show lam.length - μ.length = ν.length by omega,
    Icc_self]

/-- With additive heights, every first-column assignment exists. The
only possible nonzero value is G_T at the height of the second input. -/
theorem coefficient_of_length_add (hp : IsMacdonaldP macQ macT P)
    (hl : μ.length + ν.length = lam.length) (j : ℕ) :
    IsCoefficient P μ ν lam j
      (if j = ν.length then macPair macQ macT P μ ν lam else 0) := by
  split
  · rename_i he
    subst j
    have hv := value_indices hp μ ν lam
    rw [indices_of_length_add hl,sum_singleton] at hv
    exact hv
  · apply coefficient_zero_outside hp
    rw [indices_of_length_add hl,mem_singleton]
    assumption

end SymFun.ColumnSplit
