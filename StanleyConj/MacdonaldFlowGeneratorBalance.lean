import StanleyConj.MacdonaldFlowGeneratorMixed
import StanleyConj.MacdonaldFlowGeneratorFramedBound
import StanleyConj.TangentSpaceProof

/-!
# Cancellation of the frame in the ambient character

In §3 of `879bab1:notes/macdonald_flow_tangent_cone.md`, the
trace pairing compares the frame and the two endomorphism spaces.
Here we cancel them in the character ring and then read the equality
as an equality of multisets, keeping all weight multiplicities.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical UnionCorr.Table UnionCorr.TanChar


open Window Windowing

variable (μ ν lam : YoungDiagram)

/-- The weights of a finite coordinate system, counted with multiplicity. -/
def weights {ι : Type} [Fintype ι] (w : ι → Weight) : Multiset Weight :=
  univ.val.map w

/-- Character of a finite coordinate system. -/
theorem weights_char {ι : Type} [Fintype ι] (w : ι → Weight) :
    ((weights w).map ex).sum = ∑ i, ex (w i) := by
  rw [weights, Multiset.map_map]
  rfl

/-- The skew endomorphism character twisted by one weight. -/
theorem end_char (d : Weight) :
    ((endWeights ν lam d).map ex).sum =
      ex d * qChar (skew ν lam) * conj (qChar (skew ν lam)) := by
  rw [endWeights, Multiset.map_map]
  change (∑ p ∈ skew ν lam ×ˢ skew ν lam,
      ex (d + cellWt p.1 - cellWt p.2)) = _
  rw [sum_product, qChar, conj_sum,
    show ex d * (∑ c ∈ skew ν lam, ex (cellWt c)) =
      ∑ c ∈ skew ν lam, ex d * ex (cellWt c) from mul_sum _ _ _, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp [sub_eq_add_neg, conj, ex, AddMonoidAlgebra.single_mul_single]

/-- On matrix coordinates the first index is the target. Reversing
the order of summation gives the same twisted character. -/
theorem matrix_char (d : Weight) :
    (∑ p : Skew ν lam × Skew ν lam, ex (d + cellWt p.2.val - cellWt p.1.val)) =
      ex d * qChar (skew ν lam) * conj (qChar (skew ν lam)) := by
  rw [← end_char, endWeights, Multiset.map_map]
  change _ = ∑ p ∈ skew ν lam ×ˢ skew ν lam, ex (d + cellWt p.1 - cellWt p.2)
  rw [Fintype.sum_prod_type, sum_comm, sum_product]
  rw [← sum_coe_sort (skew ν lam)]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_coe_sort (skew ν lam)]
  rfl

/-- The frame contributes the untwisted endomorphism character. -/
theorem frame_char :
    ∑ p, ex (glWt ν lam p) = qChar (skew ν lam) * conj (qChar (skew ν lam)) := by
  simpa [glWt, show ex 0 = 1 from rfl] using matrix_char ν lam 0

/-- The y variation contributes the endomorphism character with
the vertical twist. -/
theorem y_char :
    ∑ p, ex (yWeight ν lam p) =
      M 0 1 * qChar (skew ν lam) * conj (qChar (skew ν lam)) := by
  have hy : dirWt .y = wt2 0 1 := by simp [dirWt, wt2]
  simpa only [yWeight, hy, M] using matrix_char ν lam (wt2 0 1)

/-- Multiset form of the ambient character comparison, before cancelling
the frame. The direct slots are included on both sides so the right side
contains every term of `framed_bound`. -/
theorem balance {ι : Type} [Fintype ι] (h : ν ≤ lam) (s : ℕ) (L : ι → Weight)
    (hL : ∑ i, ex (L i) = smoothChar ν lam) :
    vtWts μ ν lam + directWeights ν lam s + endWeights ν lam (wt2 1 1) +
        weights (glWt ν lam) =
      tangentWts μ + weights (yWeight ν lam) + directWeights ν lam s +
        weights L + mixedWeights ν lam + endWeights ν lam (wt2 1 0) := by
  apply TSProof.multiset_eq_of_sum_ex
  have hq : qChar lam.cells = qChar (skew ν lam) + qChar ν.cells :=
    (sum_sdiff (f := fun a => ex (cellWt a)) (show ν.cells ⊆ lam.cells from h)).symm
  have hc : ∀ a b : UnionCorr.Char, conj (a+b) = conj a + conj b :=
    fun a b => AddMonoidAlgebra.mapDomain_add _ a b
  have hb : ex (wt2 1 1) = ex (wt2 1 0) * ex (wt2 0 1) := by
    change M 1 1 = M 1 0 * M 0 1
    rw [M_mul]
    simp
  simp only [vtWts, Multiset.map_add, Multiset.sum_add, TSProof.tangentWts_char,
    weights_char, hL, frame_char, y_char, mixed_char ν lam h, end_char, tanChar_eq lam,
    hq, hc, smoothChar, M, hb, skew]
  ring

end MacdonaldFlow.Cone.Generators
