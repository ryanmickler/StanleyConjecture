import StanleyConj.ShiftedCapacity
import StanleyConj.ShiftedJackCut

/-!
# Simultaneous prescription in the ordinary hook product

In each arm and leg class choose the effective lower boxes between
the required lower set and the complement of the required upper set.
The dimension inequalities make both inclusions possible. The ordinary
multiplicity-one theorem in its arm and leg form then gives the product.
-/

open Module YoungDiagram UnionCorr
open UnionCorr.StanleySmooth UnionCorr.StanleySmooth.Honeycomb
open UnionCorr.WGA UnionCorr.KTT
open scoped Classical

noncomputable section
namespace ShiftedJack.Incidence

variable {μ ν lam ρ : YoungDiagram} {T : Honeycomb.Triple} {t j a l : ℕ}

open SymFun StanleySum StanleySum.Aux StanleyDiagram Finset HookState

/-- A condition on the two inputs and another on the output. -/
def mark (R S : ℕ × ℕ → Prop) : Box μ ν lam → Prop
  | .inl c => R c.val
  | .inr (.inl c) => R c.val
  | .inr (.inr c) => S c.val

/-- The boxes of type p subject to the given position constraints. -/
def required (T : Honeycomb.Triple) (R S : ℕ × ℕ → Prop) (p : ℕ × ℕ) :=
  univ.filter fun b : Box T.μ T.ν T.lam => boxAL b = p ∧ mark R S b

/-- A count across the disjoint union is the sum of the three counts. -/
theorem required_card (T : Honeycomb.Triple) (R S : ℕ × ℕ → Prop) (a l : ℕ) :
    (required T R S (a,l)).card = (selected T.μ R a l).card +
      ((selected T.ν R a l).card + (selected T.lam S a l).card) := by
  simp only [required,selected,card_filter,Fintype.sum_sum_type]
  rfl

/-- Transposition swaps the arm and leg as well as the constraint. -/
theorem selected_swap (ρ : YoungDiagram) (R S : ℕ × ℕ → Prop)
    (h : ∀ c, R c ↔ S c.swap) (a l : ℕ) :
    (selected ρ R a l).card = (selected ρ.transpose S l a).card := by
  apply card_equiv (Horn.swapCells ρ).symm
  intro c
  simp [selected,Horn.swapCells,arm,leg,rowLen_transpose,colLen_transpose,
    h c.val,and_comm]

/-- Required effective lower hooks are the upper demand on the dual. -/
theorem required_lower (T : Honeycomb.Triple) (t j a l : ℕ) :
    (required T (col j) (row t) (a,l)).card = demand T.dual j t l a := by
  rw [required_card,selected_swap T.μ (col j) (row j) (fun _ => Iff.rfl),
    selected_swap T.ν (col j) (row j) (fun _ => Iff.rfl),
    selected_swap T.lam (row t) (col t) (fun _ => Iff.rfl)]
  rfl

/-- No old cell lies both in the specified row and in the specified column. -/
theorem separate (h : Site ρ t j 0) (c : Cell ρ) (hr : row t c.val) (hc : col j c.val) :
    False := by
  have he : c.val.2 < ρ.rowLen c.val.1 := mem_iff_lt_rowLen.mp c.property
  rw [show c.val.1 = t from hr,show c.val.2 = j from hc,h.row] at he
  exact lt_irrefl j he

/-- Select the effective lower boxes in one class, including every
prescribed lower box and excluding every prescribed upper box. -/
theorem choose_class (hc : T.One) (hm : Site T.μ t j 0) (hn : Site T.ν t j 0)
    (ho : Site T.lam t j 0) (p : ℕ × ℕ) :
    ∃ A : Finset (Box T.μ T.ν T.lam),
      required T (col j) (row t) p ⊆ A ∧
      A ⊆ (univ.filter fun b => boxAL b = p) \ required T (row t) (col j) p ∧
      A.card = finrank ℂ (Piece T p.1 p.2) := by
  rcases p with ⟨a,l⟩
  obtain ⟨hu,hl⟩ := capacities hc hm hn ho a l
  apply exists_subsuperset_card_eq
  · intro b hb
    obtain ⟨he,hlb⟩ := (mem_filter.mp hb).2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,fun hu' => ?_⟩
    have hub := (mem_filter.mp hu').2.2
    rcases b with b|b|b
    · exact separate hm b hub hlb
    · exact separate hn b hub hlb
    · exact separate ho b hlb hub
  · rw [required_lower]
    exact hl
  · rw [card_sdiff_of_subset (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩),required_card]
    exact Nat.le_sub_of_add_le (by exact (Nat.add_comm _ _).trans_le hu)

/-- The simultaneous prescription, in effective states. At multiplicity
one it is compatible with both the Jack and Macdonald products. -/
theorem simultaneous (hc : T.One) (hm : Site T.μ t j 0) (hn : Site T.ν t j 0)
    (ho : Site T.lam t j 0) :
    ∃ D : StanleyDiagram T.μ T.ν T.lam,
      (∀ b, mark (row t) (col j) b → boxState D b = U) ∧
      (∀ b, mark (col j) (row t) b → boxState D b = L) ∧
      weight D = 0 ∧
      (∀ P, IsJackP jackAlpha P → jackPair jackAlpha P T.μ T.ν T.lam =
        value (jackHook jackAlpha) D) ∧
      (∀ Q, IsMacdonaldP macQ macT Q → macPair macQ macT Q T.μ T.ν T.lam =
        value (macHook macQ macT) D) := by
  choose A hlo hhi hcard using choose_class hc hm hn ho
  let B := univ.filter fun b : Box T.μ T.ν T.lam => b ∉ A (boxAL b)
  refine ⟨diagOf B,?_,?_,common_of_lower_count hc _ ?_⟩
  · intro b hb
    have hx : b ∉ A (boxAL b) := fun h =>
      (mem_sdiff.mp (hhi _ h)).2 (mem_filter.mpr ⟨mem_univ _,rfl,hb⟩)
    simp [boxState_diagOf,B,hx]
  · intro b hb
    have hx := hlo (boxAL b) (show b ∈ _ from mem_filter.mpr ⟨mem_univ _,rfl,hb⟩)
    simp [boxState_diagOf,B,hx]
  · intro p
    rw [← hcard p,armLegCount]
    congr 1
    ext b
    by_cases h : boxAL b = p
    · simp [boxState_diagOf,B,h]
    · have hne : b ∉ A p := fun he => h (mem_filter.mp (mem_sdiff.mp (hhi p he)).1).2
      simp [h,hne]

end ShiftedJack.Incidence
