import StanleyConj.MacdonaldFlowGeneratorMixed
import StanleyConj.MacdonaldFlowGeneratorFramedBound
import StanleyConj.TangentSpaceProof

/-!
# The multiset identity relating the framed bound to the ambient character

This module proves `MacdonaldFlow.Cone.Generators.balance`: for ν ⊆ λ, any
number s of levels, and a finite family of weights whose multiset L has
the character of the free coordinates (`smoothChar ν lam`),

  V_T + D_s + βD + D = T_μ + uD + D_s + L + M + qD

as an equality of multisets of weights. Here V_T is the tangent character
of the three Hilbert schemes at I_μ, I_ν and I_λ, T_μ the tangent character
at I_μ, D_s the multiset of direct slots with s levels, D the character of
End_ℂ(W) for the skew module W := I_ν/I_λ (the weights of the frame
coordinates), uD, qD and βD the twists of D by u, q and β (uD consists of
the weights of the entries of the matrix Y of the window chart), and M
the mixed hook character. The proof is an identity in the character ring, by `mixed_char`, the
formula for the tangent character and the decomposition of the cells of λ into those of ν and those
of λ/ν. An equality of characters with nonnegative multiplicities is an equality of multisets
(`UnionCorr.TSProof.multiset_eq_of_sum_ex`), so every multiplicity is kept.

The right side minus M and qD is the right side of the framed bound
C + D ≤ T_μ + uD + D_s + L, so the two together give
C + M + qD ≤ V_T + D_s + βD (`weightMultiplicity_add_le`). This is item 4 of the
section "Constructing the presentation" of
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`.

## Notation

Characters lie in the group ring `UnionCorr.Char` of the weight lattice,
with basis elements e^{d} (`ex d`). For a set S of cells, Q_S (`qChar S`)
is the sum of the weights of the cells in S, and Q_W is that of the cells
of λ/ν. The star (`conj`) inverts every weight. A cell (r, c) has weight
wt(r, c) := q^c u^r, where q and u := t⁻¹ are the plane characters, and
β := qu.

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §3, the
trace identity H − uH^* = (1 − u)D and (6);
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
"Constructing the presentation", item 4.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical UnionCorr.Table UnionCorr.TanChar


open Window Windowing

variable (μ ν lam : YoungDiagram)

/-- The multiset of the weights w_i of a finite family of coordinates. -/
def weights {ι : Type} [Fintype ι] (w : ι → Weight) : Multiset Weight :=
  univ.val.map w

/-- The character of the multiset of the weights w_i is Σ_i e^{w_i}. -/
theorem weights_char {ι : Type} [Fintype ι] (w : ι → Weight) :
    ((weights w).map ex).sum = ∑ i, ex (w i) := by
  rw [weights, Multiset.map_map]
  rfl

/-- The character of dD, the weights of End_ℂ(W) twisted by d (`endWeights`),
is e^{d} · Q_W · Q_W^*. -/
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

/-- The sum over the pairs (a, b) of cells of λ/ν of e^{d} · wt(b)/wt(a) is
e^{d} · Q_W · Q_W^*. For the entry of a matrix on W in row a and column b,
wt(b)/wt(a) is the weight of its source cell b divided by that of its
target cell a. -/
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

/-- The character of the frame coordinates is D = Q_W · Q_W^*. -/
theorem frame_char :
    ∑ p, ex (glWt ν lam p) = qChar (skew ν lam) * conj (qChar (skew ν lam)) := by
  simpa [glWt, show ex 0 = 1 from rfl] using matrix_char ν lam 0

/-- The character of the entries of the matrix of y on W is uD = u · Q_W · Q_W^*. -/
theorem y_char :
    ∑ p, ex (yWeight ν lam p) =
      M 0 1 * qChar (skew ν lam) * conj (qChar (skew ν lam)) := by
  have hy : dirWt .y = wt2 0 1 := by simp [dirWt, wt2]
  simpa only [yWeight, hy, M] using matrix_char ν lam (wt2 0 1)

/-- Let ν ⊆ λ, let s be a natural number and let L be a finite family of
weights whose characters sum to the character of the free coordinates
(`smoothChar ν lam`). Then

  V_T + D_s + βD + D = T_μ + uD + D_s + L + M + qD

as multisets, where D is the multiset of frame weights and uD that of the
entries of Y. The proof compares characters, using `mixed_char`, the
tangent character formula and Q_λ = Q_W + Q_ν. In `weightMultiplicity_add_le` the
terms D on the left and T_μ + uD + D_s + L on the right are those of
`framed_bound`, which is why D_s appears on both sides. -/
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
