import StanleyConj.Hook21FlowPivot

/-!
# Mickler's reference hook product and the full cleared hook wall

**Source.** Mickler, *Macdonald Littlewood–Richardson coefficients via
congruences*, unpublished manuscript `hidden_structure_2/wall_factorization.tex`,
version of 5 September 2026 (Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`,
commit `340f07f6`), `prop:dictionary`, `def:Un`, `eq:UnvsUall` and `eq:stanleydef`.

**Notation.** We use the notation of `Hook21FlowPivot`. M_e is the lattice monomial
of the box e = (i, j), Δ = ∏_e (1 − M_e) is the all-upper lattice product, W_b is the
double star of b and W_b ∖ {b} its window, and the bounded sum with weight F_{k,n} is
the cleared hook numerator for arbitrary node values. In the results about the
Macdonald coefficient, B = t/q, β = q/t, η = 1 − t/q, H_k is the common first-column scalar, M_p is
the pivot monomial, A_n(B, U, g, p) is the active pivot completion, E₁ is the
endpoint factor and G_T is the Macdonald coefficient of T = (μ, ν; λ), with the
hook (2,1^k) as the first input μ.

For i < j Mickler uses the conjugate monomial M̄_ij := (B M_ij)⁻¹ (`prop:dictionary`).
Its lower hook is 1 − B M̄_ij = 1 − M_ij⁻¹. The reference hook product 𝖴ₙ (written U_n
in the manuscript, `def:Un`) has this lower hook at the boxes with i < j and the
upper hook 1 − M_ij at the other boxes. By `eq:UnvsUall`, 𝖴ₙ is Δ times the signed
monomial (−1)^{n(n−1)/2} / ∏_{i<j} M_ij. This monomial multiplies the whole active
factor, and the endpoint factor E₁ is unchanged.
-/

noncomputable section
open Finset SymFun UnionCorr Hook21
namespace MacdonaldFlow.Hook
variable {K : Type} [Field K] {n k : ℕ} {ν lam : YoungDiagram}

/-- The boxes (i, j) with i < j, where the reference hook product has the conjugate
lower hook. -/
def conjugateBoxes (n : ℕ) : Finset (Box n) := univ.filter fun e => e.1 < e.2

/-- There are n(n − 1)/2 boxes (i, j) with i < j. This is the exponent of the sign in
`eq:UnvsUall`. -/
theorem card_conjugateBoxes (n : ℕ) : (conjugateBoxes n).card = n.choose 2 := by
  rw [conjugateBoxes,card_filter,Fintype.sum_prod_type,sum_comm]
  have h (j : Fin n) : (∑ i : Fin n, if i < j then 1 else 0) = j.val := by
    have he : univ.filter (fun i => i < j) = Iio j := by ext; simp
    rw [← card_filter,he,Fin.card_Iio]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n,sum_range_id,Nat.choose_two_right]

/-- Mickler's reference hook product (`def:Un`)

  𝖴ₙ := ∏_{i<j} (1 − M_ij⁻¹) · ∏_{i ≥ j} (1 − M_ij).

The factor at a box with i < j is the lower hook of the conjugate monomial
(B M_ij)⁻¹. -/
def mixedProduct (M : Box n → K) :=
  ∏ e, if e.1 < e.2 then 1 - (M e)⁻¹ else 1 - M e

/-- The signed monomial (−1)^{n(n−1)/2} / ∏_{i<j} M_ij of `eq:UnvsUall`, which converts
the all-upper product Δ into 𝖴ₙ. -/
def mixedUnit (M : Box n → K) := (-1 : K) ^ n.choose 2 / ∏ e ∈ conjugateBoxes n, M e

/-- Mickler, `eq:UnvsUall`. If M_ij ≠ 0 for every box with i < j, then

  𝖴ₙ = (−1)^{n(n−1)/2} Δ / ∏_{i<j} M_ij.

No upper factor 1 − M_e needs to be nonzero, so the identity also holds on the
walls. The monomials M_e need not have rank one. -/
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

/-- The active pivot completion with Mickler's reference hook product. Let P be a
Macdonald family, ν ⊆ λ and |λ| = |ν| + k + 2, and suppose that 1 − M_e ≠ 0 for every
box e at the physical nodes. Then

  (−1)^{n(n−1)/2} / ∏_{i<j} M_ij · G_T = E₁ · H_k β^{n−1} · A_n(t/q, 𝖴ₙ, 𝔤ₙ, M_p).

The endpoint factor E₁ and the scalar H_k β^{n−1} are the same as in
`macPair_eq_active`. -/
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

/-- Let X, Z be arbitrary node values with M_b = 1 for a box b. Then the bounded sum
with weight F_{k,n} is

  H_k (q t^{k+1} − 1) β^{n−1} η · ∏_{e ∈ W_b ∖ {b}} (1 − B M_e) · ∏_{e ∉ W_b} (1 − M_e),

with B = t/q. The column correction does not contribute, because every face through
b meets at least one row and one column, and the factor η comes from b. No other
upper factor needs to be nonzero, so the formula holds at intersections of walls. -/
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
