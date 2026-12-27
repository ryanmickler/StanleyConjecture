import StanleyConj.HookRibbonPrefixSignatureExponents
import StanleyConj.HookRibbonFaceBinet

/-!
# Cauchy–Binet expansion for the two blocks of the prefix family

For `prefix_count.md` §3 at `6ea539c` the two determinants must use
the same intermediate subset. The negative block is transposed before
performing the expansion. In particular the two flag matrices then use
their respective original row and column labels in both blocks.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixSignature

open Finset Geo MvPolynomial Matrix

variable {n l a b : ℕ}

/-- The flag matrix on a side of a minor. For the negative block it
is the transposed adjugate of the corresponding generic matrix. -/
def factor (n : ℕ) (t side : Bool) :=
  if t then (generic n side).adjugateᵀ else generic n side

/-- The common diagonal in each separable expansion. -/
def middle (a b : ℕ) (t : Bool) :=
  mask t (if t then b else a) (diagVars (a+b+1))

/-- A matrix product with an intermediate diagonal gives a sum of
separable terms. -/
theorem diagonal_entry {R : Type} [CommRing R] (G H : Matrix (Fin n) (Fin n) R)
    (d : Fin n → R) (i j : Fin n) :
    (G * diagonal d * H) i j = ∑ z, G i z * (d z * H z j) := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.diagonal_mul]

/-- Pullback of a positive entry. -/
theorem pullback_A (i j : Fin (a+b+1)) :
    pullback a b (X (.A i j)) =
      ∑ z, factor (a+b+1) false false i z *
        (middle a b false z * factor (a+b+1) false true j z) := by
  rw [pullback,aeval_X,values,paramA,diagonal_entry]
  rfl

/-- Pullback of a transposed negative entry. -/
theorem pullback_B (i j : Fin (a+b+1)) :
    pullback a b (X (.B j i)) =
      ∑ z, factor (a+b+1) true false i z *
        (middle a b true z * factor (a+b+1) true true j z) := by
  rw [pullback,aeval_X,values,paramB,diagonal_entry,← adjugate_transpose]
  apply sum_congr rfl
  intro z _
  simp only [factor,transpose_apply,middle,↓reduceIte]
  ring

/-- The matrix of separable entries in the selected rows and columns. -/
def selected (t : Bool) (r s : Fin l ↪o Fin (a+b+1)) :=
  Matrix.of fun i j => ∑ z, factor (a+b+1) t false (r i) z *
    (middle a b t z * factor (a+b+1) t true (s j) z)

/-- Change from the original determinant to the common U,V array
convention, transposing the second minor. -/
theorem pullback_minor (t : Bool) (r s : Fin l ↪o Fin (a+b+1)) :
    pullback a b (minor t r s) = (selected (a := a) (b := b) t r s).det := by
  unfold minor
  change (pullback a b).toRingHom _ = _
  rw [RingHom.map_det]
  cases t
  · congr 1
    apply Matrix.ext
    intro i j
    exact pullback_A (a := a) (b := b) (r i) (s j)
  · rw [← det_transpose]
    congr 1
    apply Matrix.ext
    intro i j
    exact pullback_B (a := a) (b := b) (r i) (s j)

/-- Choices of intermediate indices of the minor size. -/
abbrev Choices (n l : ℕ) := ↥((univ : Finset (Fin n)).powersetCard l)

/-- A single Cauchy–Binet summand with independent flag rows and the
same enumeration of the selected middle indices in both determinants. -/
def summand (t : Bool) (r s : Fin l ↪o Fin (a+b+1)) (D : Choices (a+b+1) l) :=
  (∏ i, middle a b t (minorIndex D i)) *
    (Matrix.of fun i k => factor (a+b+1) t false (r i) (minorIndex D k)).det *
    (Matrix.of fun j k => factor (a+b+1) t true (s j) (minorIndex D k)).det

/-- **Expansion for each rank and both orientations.** Each subset
contributes one product of diagonal variables and two flag determinants. -/
theorem pullback_minor_sum (t : Bool) (r s : Fin l ↪o Fin (a+b+1)) :
    pullback a b (minor t r s) =
      ∑ D : Choices (a+b+1) l, summand (a := a) (b := b) t r s D := by
  rw [pullback_minor]
  exact det_sum_separable (fun i => factor _ t false (r i))
    (fun j => factor _ t true (s j)) (middle a b t)

/-- The term vanishes if even one intermediate variable is outside
the allowed diagonal block. -/
theorem summand_zero (t : Bool) (r s : Fin l ↪o Fin (a+b+1))
    (D : Choices (a+b+1) l) (z : Fin (a+b+1)) (hz : z ∈ D.val)
    (h : (if t then b else a) ≤ (if t then z.rev else z).val) :
    summand (a := a) (b := b) t r s D = 0 := by
  let e : Fin l ≃ ↥D.val := (equivFinOfCardEq (mem_powersetCard.mp D.property).2).symm
  obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
  have eq : minorIndex D i = z := congrArg Subtype.val hi
  rw [summand,prod_eq_zero (mem_univ i),zero_mul,zero_mul]
  rw [eq,middle,mask,ite_eq_right h.not_gt]

end SymFun.HookRibbon.Circular.PrefixSignature
