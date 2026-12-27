import StanleyConj.HookRibbonInitialWindowAvoidance
import StanleyConj.HookRibbonInitialCornerComparison

/-!
# Extending the diagonal comparison to the full squares

Codex, `bdd_circular_facets.md` §§2 and 4 at 52e4bc7 (unpublished). Use
the original indices on the entire squares, including off-line cells.
Within equal degree and product score, prefer monomials using more
variables from the indicated support, counted with multiplicity.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial
open scoped MonomialOrder

variable {p : ℕ} {S : Finset (NCoord p)}

/-- Matrix indexing on the original line extended to both full squares.
The first index is a row and the second a column. -/
def sqCell (t : Bool) (i j : Fin p) := lineEntry true t j i

/-- Matrix indices, including the choice of block, are unambiguous. -/
theorem sqCell_eq {s t : Bool} {i j i' j' : Fin p} :
    sqCell t i j = sqCell s i' j' ↔ t = s ∧ i = i' ∧ j = j' := by
  cases t <;> cases s <;> simp [sqCell,lineEntry]

/-- Full-square variable score without reflection of the off-line cells. -/
def sqProduct : NCoord p → ℕ
  | .A i j | .B i j => (j.val+1)*(i.val+1)

/-- The score of one variable. -/
theorem sqProduct_cell (t : Bool) (i j : Fin p) :
    sqProduct (sqCell t i j) = (j.val+1)*(i.val+1) := by cases t <;> rfl

/-- Score after comparison by ordinary degree. -/
def sqScore : (NCoord p →₀ ℕ) →+ ℕ := Finsupp.weight sqProduct

/-- Multiplicity count on a support. -/
def insideCount (S : Finset (NCoord p)) : (NCoord p →₀ ℕ) →+ ℕ :=
  Finsupp.weight (fun c => if c ∈ S then 1 else 0)

/-- Ordinary degree bounds the count, with equality precisely for
a monomial on the support. -/
theorem insideCount_eq (S : Finset (NCoord p)) (d : NCoord p →₀ ℕ) :
    insideCount S d ≤ d.degree ∧ (insideCount S d = d.degree ↔ d.support ⊆ S) := by
  rw [insideCount,Finsupp.weight_eq_sum,Finsupp.degree_eq_sum]
  simp only [smul_eq_mul]
  have hl (c : NCoord p) (_ : c ∈ univ) : d c * (if c ∈ S then 1 else 0) ≤ d c := by
    split <;> simp
  refine ⟨sum_le_sum hl,?_,?_⟩
  · intro he c hc
    by_contra hn
    apply (sum_lt_sum hl ⟨c,mem_univ _,?_⟩).ne he
    rw [ite_eq_right hn,mul_zero]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc)
  · intro hs
    apply sum_congr rfl
    intro c _
    by_cases h : c ∈ d.support
    · rw [ite_eq_left (hs h),mul_one]
    · simp [Finsupp.notMem_support_iff.mp h]

/-- Additive key for the full-square order. -/
def sqKey (S : Finset (NCoord p)) :
    (NCoord p →₀ ℕ) →+ (ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ (chainOrder p).syn) where
  toFun d := toLex (d.degree,toLex (sqScore d,toLex (insideCount S d,(chainOrder p).toSyn d)))
  map_zero' := by simp
  map_add' _ _ := by simp only [map_add]; rfl

/-- The full-square order. It is used only in the diagonal stage. -/
def sqOrder (S : Finset (NCoord p)) : MonomialOrder.{0,0} (NCoord p) :=
  orderFromKey (sqKey S)
    (fun _ _ h => (chainOrder p).toSyn.injective
      (congrArg (fun k => (ofLex (ofLex (ofLex k).2).2).2) h)) (by
    intro d e h
    rcases h.eq_or_lt with h|h
    · exact le_of_eq (congrArg _ h)
    apply le_of_lt
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    change d.degree < e.degree
    rw [Finsupp.degree_eq_sum,Finsupp.degree_eq_sum]
    refine sum_lt_sum (fun i _ => h.le i) ?_
    by_contra! hn
    exact h.not_ge fun i => hn i (mem_univ _))

/-- Strict comparison by score once degree is fixed. -/
theorem sqOrder_lt {d e : NCoord p →₀ ℕ} (hd : d.degree = e.degree)
    (h : sqScore d < sqScore e ∨ sqScore d = sqScore e ∧ insideCount S d < insideCount S e) :
    d ≺[sqOrder S] e := by
  change sqKey S d < sqKey S e
  apply Prod.Lex.toLex_lt_toLex.mpr
  right
  refine ⟨hd,Prod.Lex.toLex_lt_toLex.mpr ?_⟩
  exact h.imp_right fun he => ⟨he.1,Prod.Lex.toLex_lt_toLex.mpr (Or.inl he.2)⟩

/-- The substitution proof requires ordinary degree to be compared first. -/
theorem sqOrder_degree (S : Finset (NCoord p)) (d e : NCoord p →₀ ℕ)
    (h : d ≼[sqOrder S] e) : d.degree ≤ e.degree := by
  by_contra! hn
  exact h.not_gt (show sqKey S e < sqKey S d from Prod.Lex.toLex_lt_toLex.mpr (Or.inl hn))

/-- The diagonal order satisfies the two-row inequalities in
each full square. -/
theorem sqOrder_monge (S : Finset (NCoord p)) (t : Bool) :
    DiagMonge (sqOrder S) (fun i j => Finsupp.single (sqCell t i j) 1) := by
  intro i i' j j' hi hj
  rcases hi.eq_or_lt with rfl|hi
  · exact le_of_eq (congrArg _ (add_comm _ _))
  rcases hj.eq_or_lt with rfl|hj
  · exact le_rfl
  apply le_of_lt
  apply sqOrder_lt
  · simp [Finsupp.degree_single]
  left
  simp only [sqScore,map_add,Finsupp.weight_single,sqProduct_cell,one_smul]
  have hi' : (i.val : ℤ) < i'.val := by exact_mod_cast (show i.val < i'.val from hi)
  have hj' : (j.val : ℤ) < j'.val := by exact_mod_cast (show j.val < j'.val from hj)
  zify
  nlinarith [mul_pos (sub_pos.mpr hi') (sub_pos.mpr hj')]

end SymFun.HookRibbon.Circular
