import StanleyConj.HookRibbonPrefixSignatureColumns
import StanleyConj.HookRibbonPrefixSignatureCount
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Polynomial representatives of the signed chains

Section 3 of `prefix_count.md` at `6ea539c`. Each column supplies
a minor, on the two increasing lists of positions where that column
grew. We use A for the positive parts and the transpose of B for
the negative parts. From the two top partition weights we obtain
the ordinary degree bound required for the filtered quotient.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixSignature

open Finset Geo MvPolynomial

variable {n k a b : ℕ}

/-- A minor on a pair of strictly increasing lists in common array order.
The determinant of the transpose equals the determinant, so the negative
case may read the selected rows as columns of B. -/
def minor (t : Bool) (r s : Fin k ↪o Fin n) : MvPolynomial (NCoord n) ℂ :=
  (Matrix.of fun i j => (X (if t then NCoord.B (s i) (r j) else NCoord.A (r i) (s j)) :
    MvPolynomial (NCoord n) ℂ)).det

/-- A full rank minor contributes at most one degree per box. -/
theorem minor_degree_le (t : Bool) (r s : Fin k ↪o Fin n) :
    (minor t r s).totalDegree ≤ k := by
  rw [minor,Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [← map_intCast (C : ℂ →+* MvPolynomial (NCoord n) ℂ),totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  simp [Matrix.of_apply,totalDegree_X]

/-- Row labels of a boundary column in increasing order. -/
def Boundary.rowList (q : Boundary n) (h : ℕ) : Fin (level n (q.rows n) h) ↪o Fin n :=
  (letters n q.rows h).orderEmbOfFin (q.rowChain.card_letters h)

/-- Column labels in the same number as the row labels by the common top. -/
def Boundary.colList (q : Boundary n) (h : ℕ) : Fin (level n (q.rows n) h) ↪o Fin n :=
  (letters n q.cols h).orderEmbOfFin (by rw [q.colChain.card_letters,q.top])

/-- Every minor actually used by the representative has positive size. -/
theorem Boundary.level_pos (q : Boundary n) {h : ℕ} (hh : h < q.rows n 0) :
    0 < level n (q.rows n) h := by
  by_cases e : n = 0
  · subst n
    rw [q.rowChain.zero] at hh
    exact (Nat.not_lt_zero _ hh).elim
  exact (lt_level_iff (q.rowChain.antitone le_rfl) (Nat.pos_of_ne_zero e)).mpr hh

/-- Product of minors for one unsigned pair of tableaux. -/
def block (t : Bool) (q : Boundary n) : MvPolynomial (NCoord n) ℂ :=
  ∏ h ∈ range (q.rows n 0), minor t (q.rowList h) (q.colList h)

/-- The sum of the minor sizes is the weight of the common top. -/
theorem block_degree_le (t : Bool) (q : Boundary n) :
    (block t q).totalDegree ≤ weight n (q.rows n) := by
  rw [block,← level_sum (q.rowChain.antitone le_rfl)]
  exact (totalDegree_finsetProd _ _).trans (sum_le_sum fun _ _ => minor_degree_le _ _ _)

/-- The polynomial indexed by the two signed chains. -/
def representative (w : Signatures a b) : MvPolynomial (NCoord (a+b+1)) ℂ :=
  block false w.pos * block true w.neg

/-- The signed-chain weight bounds the ordinary degree of its representative. -/
theorem representative_degree (w : Signatures a b) :
    (representative w).totalDegree ≤ w.degree :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (block_degree_le _ _) (block_degree_le _ _))

/-- The concrete independence claim for the minor products in the
quotient by the reduced circular ideal. -/
def MinorIndependence (a b : ℕ) : Prop :=
  LinearIndependent ℂ (fun w : Signatures a b =>
    ((Zideal a b).restrictScalars ℂ).mkQ (representative w))

/-- With independence of the explicit minor products, the prefix
binomial sum is a lower bound in every degree and every rank. -/
theorem count_le_of_minors {Δ : Finset (Finset (NCoord (a+b+1)))}
    (h : Presents a b Δ) (ind : MinorIndependence a b) (N : ℕ) :
    (∑ S ∈ Δ, N.choose S.card) ≤ filteredHilbert ((Zideal a b).restrictScalars ℂ) N :=
  count_le_filteredHilbert h ⟨representative,representative_degree,ind⟩ N

end SymFun.HookRibbon.Circular.PrefixSignature
