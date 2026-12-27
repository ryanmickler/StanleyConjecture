import StanleyConj.HookRibbonGermCoefficient
import StanleyConj.HookRibbonNodalChamber
import StanleyConj.HookRibbonDilation

/-!
# Weighted dilation in the matrix torus

At fixed `q,t` each entry of `A` has weight `k_A` and each entry of `B`
has weight `k_B`. In the polynomial coordinates `t = s u^(k_A+k_B)`,
each span receives `u^k_A` and each gap receives `u^k_B`. The plane,
dilation, span and gap variables remain independent. The construction
allows further axes for the normal equations.

These are the variables of `HookRibbonDilation`. We realize that
substitution by a character map on the geometric grading and compute
the weights of the two pivots as well as the entries.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial Circular Nodal
open Finsupp (single)

variable {σ : Type} {p a b : ℕ} (x : Dilation.Var p ↪ σ) (kA kB : ℕ)

/-- The independent variables `q,s,u,L_i,W_i` give a chamber. An
embedding of the variables allows the target to include further
variables for the normal directions. -/
def weightedChamber : Chamber σ p where
  delta := single (x (some .q)) 1 - single (x (some .t)) 1
  diag i := single (x (some .q)) 1 +
    (single (x none) kA + single (x (some (.span i))) 1)
  gap i := single (x (some .t)) 1 +
    (single (x none) kB + single (x (some (.gap i))) 1)
  diag_bound := by
    intro i j
    classical
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  gap_bound := by
    intro i _ j
    classical
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  pos := ⟨x (some .q), by simp⟩
  neg := ⟨x (some .t), by simp⟩

/-- The exponents of the chamber are the unit vector of each variable
plus its prescribed power of `u`. The formula includes the unused last gap. -/
theorem weightedChamber_exponent (v : HookVar p) :
    (weightedChamber x kA kB).exponent v =
      single (x none) (Dilation.varWeight kA kB v) + single (x (some v)) 1 := by
  classical
  have hq : (weightedChamber x kA kB).delta.mapRange Int.toNat rfl =
      single (x (some .q)) 1 := by
    ext j
    by_cases h : x (some .q) = j
    · subst j
      simp [weightedChamber]
    simp [weightedChamber, Finsupp.single_apply, h]
    split <;> decide
  have ht : (weightedChamber x kA kB).delta.mapRange (fun n => (-n).toNat) rfl =
      single (x (some .t)) 1 := by
    ext j
    by_cases h : x (some .t) = j
    · subst j
      simp [weightedChamber]
    simp [weightedChamber, Finsupp.single_apply, h]
    split <;> decide
  cases v <;> simp only [Chamber.exponent, hq, ht, Dilation.varWeight,
    Finsupp.single_zero, zero_add] <;> simp [weightedChamber]

/-- The corresponding characters are the four substitutions of the
weighted dilation formula. -/
theorem weightedChamber_values (v : HookVar p) :
    (weightedChamber x kA kB).values v =
      indet (x none) ^ Dilation.varWeight kA kB v * indet (x (some v)) := by
  rw [Chamber.values, weightedChamber_exponent, character_add]
  simp [character_eq, Finsupp.prod_single_index]

/-- In the original ring of independent hook and dilation variables
the chamber recovers `Dilation.values` exactly. -/
theorem weightedChamber_identity (p : ℕ) (kA kB : ℕ) :
    (weightedChamber (Function.Embedding.refl (Dilation.Var p)) kA kB).values =
      Dilation.values kA kB := by
  funext v
  rw [weightedChamber_values]
  rfl

/-- Degree in `u` at fixed `t`. Since `s = t u^(-k_A-k_B)`, this is
the `u` coordinate minus `k_A+k_B` times the `s` coordinate. -/
def fixedPlaneDegree : (σ → ℤ) →+ ℤ where
  toFun m := m (x none) - (kA+kB : ℤ) * m (x (some .t))
  map_zero' := by simp
  map_add' m n := by simp only [Pi.add_apply]; ring


variable [Fintype σ]

/-- Restricting a diagonal entry to a chamber gives its diagonal
exponent vector, without passing to the character field. -/
theorem Chamber.matrixMap_diag (c : Chamber σ p) (i : Fin p) :
    c.matrixMap (tt i i) = fun j => (c.diag i j : ℤ) := by
  apply Nodal.laurent_injective
  rw [laurent_matrixMap, laurent_nat, ← chamber_diag]
  exact matrixCharacter_A _ _ _ i i

/-- The inverse entry on the first superdiagonal gives the gap
exponent vector. -/
theorem Chamber.matrixMap_gap (c : Chamber σ p) (i : Fin p) (hi : i.val+1 < p) :
    c.matrixMap (-tt i ⟨i.val+1,hi⟩) = fun j => (c.gap i j : ℤ) := by
  apply Nodal.laurent_injective
  rw [map_neg, laurent_neg, laurent_matrixMap, laurent_nat, ← chamber_gap c i hi]
  conv_rhs => rw [← inv_div]
  exact congrArg (fun z : Rat σ => z⁻¹) (matrixCharacter_A (c.values .q / c.values .t)
    (nodeXU c.values) (nodeYU c.values) i ⟨i.val+1,hi⟩)

/-- The sum of the two entry weights is the loop weight. -/
theorem weightedChamber_beta :
    fixedPlaneDegree x kA kB ((weightedChamber x kA kB).matrixMap bet) = (kA+kB : ℤ) := by
  have he (c : Chamber σ p) : c.matrixMap bet = fun i => c.delta i := by
    apply Nodal.laurent_injective
    rw [Chamber.laurent_matrixMap, chamber_beta]
    simp [matrixCharacter, bet, Finsupp.prod_single_index]
  rw [he]
  simp [fixedPlaneDegree, weightedChamber]

/-- At fixed `q,t` the powers assigned to the spans and gaps give
one common degree `k_A` on the entire first matrix. A diagonal and
the next superdiagonal give the same degree, so successive columns
have the same degree. -/
theorem weightedChamber_entry (i j : Fin p) :
    fixedPlaneDegree x kA kB ((weightedChamber x kA kB).matrixMap (tt i j)) = kA := by
  let c := weightedChamber x kA kB
  let d := (fixedPlaneDegree x kA kB).comp c.matrixMap
  have hd (l : Fin p) : d (tt l l) = kA := by
    rw [AddMonoidHom.comp_apply, Chamber.matrixMap_diag]
    simp [fixedPlaneDegree, c, weightedChamber]
  have hg (l : Fin p) (hl : l.val+1 < p) : d (-tt l ⟨l.val+1,hl⟩) = -(kA : ℤ) := by
    rw [AddMonoidHom.comp_apply, Chamber.matrixMap_gap]
    simp [fixedPlaneDegree, c, weightedChamber]
  let z : Fin p := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hcol (m : ℕ) (hm : m < p) : d (col (⟨m,hm⟩ : Fin p)) = d (col z) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      let l : Fin p := ⟨m, by omega⟩
      have ha := hd l
      have hb := hg l hm
      simp only [tt, map_add, map_neg] at ha hb
      change -(d (row l) + d (col (⟨m+1,hm⟩ : Fin p))) = _ at hb
      have hc : d (col l) = d (col z) := ih l.isLt
      omega
  change d (tt i j) = _
  have h := hd i
  rw [tt, map_add, hcol i i.isLt] at h
  rw [tt, map_add, hcol j j.isLt]
  exact h

/-- The degrees of the matrices and two pivots for the action on the
matrix germ. No sign assumption on the two pivot degrees is required. -/
def matrixDilationDegree (a b kA kB : ℕ) : YCoord (a+b+1) → ℤ
  | .A _ _ => kA
  | .B _ _ => kB
  | .U => ((a : ℤ)+1)*kA - b*kB
  | .V => ((b : ℤ)+1)*kB - a*kA

/-- **Weights of the geometric dilation.** The chamber on the actual
cone gives the prescribed degrees on the matrix block. The pivot
weights are forced by the determinant and product relations. -/
theorem weightedChamber_degree (x : Dilation.Var (a+b+1) ↪ σ)
    {E : Type} (v : YCoord (a+b+1) → TBasis →₀ ℤ) (r : E → σ → ℤ)
    (y : YCoord (a+b+1)) :
    fixedPlaneDegree x kA kB ((weightedChamber x kA kB).germMap r (germWeights a b E v y)) =
      matrixDilationDegree a b kA kB y := by
  rw [Chamber.germMap_weight]
  cases y <;> simp only [matrixDilationDegree, wY, map_sub, map_sum, map_zsmul,
    weightedChamber_entry, weightedChamber_beta, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  all_goals try simp only [nsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Nat.cast_add, Nat.cast_one]
  all_goals ring

end SymFun.HookRibbon.Characters
