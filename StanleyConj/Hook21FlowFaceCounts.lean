import StanleyConj.Hook21FlowMeszaros
import Mathlib.RingTheory.Polynomial.Bernstein

/-!
# Face counts of triangulations of the hook cone

Notation is as in `Hook21FlowMeszaros`: E is the lattice square of n × n boxes, a
triangulation D of ∇ₙ is one in Lean's sense, and #V(G) is the number of rows and columns met
by a set G of boxes. For a face G of D, #V(G) = |G| + c(G), where c(G) is the number of
connected components of G (`Triangulation.mickler2026_face_components`).

## Main result

* `Triangulation.faceCount_eq`: for all v and j, the number of faces of D with j boxes and
  #V(G) = v is the same for every triangulation D. Equivalently, the number of faces with j
  boxes and c components is the same for every triangulation. For n > 0, the case v = 2n,
  j = 2n − 1 counts the maximal faces, whose graphs are the spanning trees of K_{n,n}.

## Proof

Take the weight that is 1 at v and 0 elsewhere, and the constant node values Xⱼ = m, Zᵢ = 1.
Then every box has the monomial m, and `Triangulation.bounded_eq_faces` writes the bounded
sum, which does not depend on D, as

  Σ_{G ∈ D, #V(G) = v} m^{|G|} (1 − m)^{n² − |G|}.

This holds for every rational m, so the polynomial Σ_G X^{|G|} (1 − X)^{n² − |G|} is the same
for every triangulation. Grouping the faces by |G| writes it in the Bernstein basis of degree
n², with coefficient (number of faces with j boxes)/C(n², j) at the j-th basis polynomial. The
Bernstein polynomials are linearly independent (`bernsteinPolynomial.linearIndependent`), so
the counts agree.

**Sources.** Kálmán and Postnikov, *Root polytopes, Tutte polynomials, and a duality theorem
for bipartite graphs*, Proc. Lond. Math. Soc. 114 (2017), in the numbering of
arXiv:1602.04449v1: by §3 the simplices of a triangulation of the root polytope Q_G
correspond to forests of G, and Theorem 3.10 shows that all triangulations of Q_G have the
same h-vector. For the root polytope of K_{n,n}, the count of faces with j boxes, summed over
v, is therefore the same for every triangulation. The refinement by v also follows from known
results on unimodular triangulations, for example by counting the interior faces of the
restriction of D to each face of Q_{K_{n,n}} as in their Theorem 5.1. The proof here, from the
cleared expansion of the bounded sum, is ours.
-/

noncomputable section
open Finset Polynomial

namespace MacdonaldFlow.Hook

variable {n : ℕ}

/-- The number of faces of D with j boxes and #V(G) = v, that is with j boxes and v − j
connected components. -/
def faceCount (D : Triangulation n) (v j : ℕ) : ℕ :=
  (D.faces.filter fun G => vertices G = v ∧ G.card = j).card

/-- The polynomial Σ_G X^{|G|} (1 − X)^{n² − |G|} over the faces G of D with #V(G) = v. -/
def facePolynomial (D : Triangulation n) (v : ℕ) : ℚ[X] :=
  ∑ G ∈ D.faces with vertices G = v, X ^ G.card * (1 - X) ^ (n * n - G.card)

/-- The value of the face polynomial at m is the bounded sum with the weight that is 1 at v
and 0 elsewhere, at the constant node values Xⱼ = m and Zᵢ = 1. -/
theorem eval_facePolynomial (D : Triangulation n) (v : ℕ) (m : ℚ) :
    (facePolynomial D v).eval m =
      bounded (n := n) (fun h => if h = v then (1 : ℚ) else 0) (fun _ => m) (fun _ => 1) := by
  rw [D.bounded_eq_faces, facePolynomial, eval_finsetSum, sum_filter]
  refine sum_congr rfl fun G _ => ?_
  simp only [clearedFace, node, one_mul, prod_const, card_univ_sdiff, Fintype.card_prod,
    Fintype.card_fin]
  split_ifs <;> simp

/-- The face polynomial with v vertices is the same for every triangulation. -/
theorem facePolynomial_eq (D D' : Triangulation n) (v : ℕ) :
    facePolynomial D v = facePolynomial D' v :=
  Polynomial.funext fun m => by rw [eval_facePolynomial, eval_facePolynomial]

/-- A set of boxes has at most n² boxes. -/
theorem card_le_boxes (G : Finset (Box n)) : G.card ≤ n * n := by
  have h := card_le_univ G
  simpa only [Fintype.card_prod, Fintype.card_fin] using h

/-- The face polynomial in the Bernstein basis of degree n²: its coefficient at the j-th basis
polynomial is the number of faces with j boxes and v vertices, divided by C(n², j). -/
theorem facePolynomial_eq_bernstein (D : Triangulation n) (v : ℕ) :
    facePolynomial D v = ∑ j : Fin (n * n + 1),
      ((faceCount D v j : ℚ) / ((n * n).choose j : ℚ)) • bernsteinPolynomial ℚ (n * n) j := by
  have hmaps : ∀ G ∈ D.faces.filter (fun G => vertices G = v),
      G.card ∈ range (n * n + 1) :=
    fun G _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_boxes G))
  rw [facePolynomial, ← sum_fiberwise_of_maps_to hmaps, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  have hc : ((n * n).choose j : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)).ne'
  rw [sum_congr rfl fun G hG => by rw [(mem_filter.mp hG).2], sum_const, filter_filter,
    bernsteinPolynomial, faceCount, nsmul_eq_mul, smul_eq_C_mul, ← C_eq_natCast,
    ← C_eq_natCast]
  simp only [← mul_assoc, ← C_mul, div_mul_cancel₀ _ hc]

/-- For all v and j, the number of faces of D with j boxes and #V(G) = v, that is with j
boxes and v − j connected components, is the same for every triangulation D of ∇ₙ in Lean's
sense. The proof compares the coefficients of the face polynomials in the Bernstein basis
(`facePolynomial_eq`, `facePolynomial_eq_bernstein`). -/
theorem Triangulation.faceCount_eq (D D' : Triangulation n) (v j : ℕ) :
    faceCount D v j = faceCount D' v j := by
  by_cases hj : j ≤ n * n
  · have h := (facePolynomial_eq_bernstein D v).symm.trans
      ((facePolynomial_eq D D' v).trans (facePolynomial_eq_bernstein D' v))
    have hc : ((n * n).choose j : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
    have hl := Fintype.linearIndependent_iffₛ.mp (bernsteinPolynomial.linearIndependent (n * n))
      _ _ h ⟨j, Nat.lt_succ_of_le hj⟩
    rw [div_left_inj' hc] at hl
    exact_mod_cast hl
  · have h0 (E : Triangulation n) : faceCount E v j = 0 := by
      rw [faceCount, card_eq_zero, filter_eq_empty_iff]
      rintro G - ⟨-, hG⟩
      have := card_le_boxes G
      omega
    rw [h0 D, h0 D']

end MacdonaldFlow.Hook
