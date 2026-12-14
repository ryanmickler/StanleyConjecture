import StanleyConj.Hook21FlowPivot

/-!
# Mickler's mixed lattice product and the full cleared hook wall

Mickler, *Macdonald Littlewood-Richardson coefficients via congruences*,
`hidden_structure_2/wall_factorization.tex`, blob
`01e14a87271fab179fea2e302f5acce9b64ee76a`, `prop:dictionary`,
`eq:UnvsUall` and `eq:stanleydef`. On i < j the lower hook of the
conjugate monomial (B Mᵢⱼ)⁻¹ is 1 − Mᵢⱼ⁻¹. The signed monomial
converting Δ to the mixed lattice product acts on the entire active
factor. The endpoint factor remains separate.
-/

noncomputable section
open Finset SymFun UnionCorr Hook21
namespace MacdonaldFlow.Hook
variable {K : Type} [Field K] {n k : ℕ} {ν lam : YoungDiagram}

/-- The strictly upper triangular lattice boxes in the mixed product. -/
def conjugateBoxes (n : ℕ) : Finset (Box n) := univ.filter fun e => e.1 < e.2

/-- The number of conjugate boxes is the exponent of the sign. -/
theorem card_conjugateBoxes (n : ℕ) : (conjugateBoxes n).card = n.choose 2 := by
  rw [conjugateBoxes,card_filter,Fintype.sum_prod_type,sum_comm]
  have h (j : Fin n) : (∑ i : Fin n, if i < j then 1 else 0) = j.val := by
    have he : univ.filter (fun i => i < j) = Iio j := by ext; simp
    rw [← card_filter,he,Fin.card_Iio]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n,sum_range_id,Nat.choose_two_right]

/-- Mickler's product 𝒰ₙ with the conjugate lower hook at i < j and
the upper hook everywhere else. -/
def mixedProduct (M : Box n → K) :=
  ∏ e, if e.1 < e.2 then 1 - (M e)⁻¹ else 1 - M e

/-- The signed monomial relating the mixed and all-upper lattice products. -/
def mixedUnit (M : Box n → K) := (-1 : K) ^ n.choose 2 / ∏ e ∈ conjugateBoxes n, M e

/-- Mickler, `eq:UnvsUall`, including the full monomial denominator.
Only the conjugate monomials need be nonzero, so the equality holds
on the upper-hook walls as well. -/
theorem mickler2026_mixed_lattice_product {M : Box n → K}
    (hm : ∀ e ∈ conjugateBoxes n, M e ≠ 0) :
    mixedProduct M = mixedUnit M * delta M := by
  rw [mixedProduct,mixedUnit,← card_conjugateBoxes,← prod_const,← prod_div_distrib,
    conjugateBoxes,prod_filter,delta,← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  by_cases h : e.1 < e.2
  · have he := hm e (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [ite_eq_left h,ite_eq_left h]
    field_simp
    ring
  · simp [h]

/-- Mickler's mixed normalization of the active pivot completion.
Away from the ray walls it gives the pairing multiplied by the unit of
`eq:UnvsUall`, with the endpoint and common hook scalars retained. -/
theorem macPair_eq_mixed_active {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (hs : (hook21 k).size + ν.size = lam.size) (hle : ν ≤ lam)
    (hm : ∀ e, 1 - node (Xnode ν lam) (Znode ν lam) e ≠ 0) :
    mixedUnit (node (Xnode ν lam) (Znode ν lam)) * macPair macQ macT P (hook21 k) ν lam =
      endpointFactor ν lam 1 * (hookScalar k * beta^(growingColumns ν lam-1) *
        mickler2026_active_pivot_completion (growingColumns ν lam) z
          (mixedProduct (node (Xnode ν lam) (Znode ν lam)))
          (latticeFactor eta (Xnode ν lam) (Znode ν lam)) (pivot k)) := by
  have hn (e : Box (growingColumns ν lam)) : node (Xnode ν lam) (Znode ν lam) e ≠ 0 := by
    unfold node Xnode Znode
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ macQ_ne_zero) (pow_ne_zero _ macT_ne_zero))
      (div_ne_zero (pow_ne_zero _ macT_ne_zero) (pow_ne_zero _ macQ_ne_zero))
  rw [macPair_eq_active hP hs hle hm,mickler2026_mixed_lattice_product (fun e _ => hn e)]
  unfold mickler2026_active_pivot_completion
  ring

/-- On any wall the column correction drops out of the full cleared
hook numerator. The remaining product includes the factor η of the
distinguished box. This holds even at a multiple wall. -/
theorem bounded_hook_wall (k : ℕ) {X Z : Fin n → QQt} {b : Box n} (hb : node X Z b = 1) :
    bounded (hookCoefficient k n) X Z =
      hookScalar k * (macQ * macT^(k+1) - 1) * beta^(n-1) * eta *
        (∏ e ∈ arms b, (1 - z * node X Z e)) * outside b (node X Z) := by
  have he : z = 1 - eta := by rw [eta,sub_sub_cancel]
  rw [he]
  apply cleared_wall _ _ _ _ hb
  intro h
  rw [hookCoefficient,sigma,ite_eq_right (by omega),ite_eq_right (by omega),
    show 2+h-1 = h+1 by omega,pow_succ]
  ring

end MacdonaldFlow.Hook
