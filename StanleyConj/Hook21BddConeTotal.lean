import StanleyConj.Hook21BddMonomial
import StanleyConj.Hook21BddPieces

/-!
# Rational sum of a single half-open cone

For equation (10) of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026),
take the binomial differences in the rays of a minimizing support.
Each removes exactly the points with a predecessor in that direction.
After the last difference only the finite set of representatives
contributes. This computes the rational sum without analytic convergence.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice

open SymFun YoungDiagram Hook21Mac Finset
open scoped Classical

variable {μ lam : YoungDiagram} {m k : ℕ}
  (hd : (KTT.stripCols μ lam).card = m+2) (b : Vertex (m+1) → ℚ)
  {F S : Finset (Index (m+1))}

/-- The integral points of the half-open parallelepiped in a cell. -/
def representatives (b : Vertex (m+1) → ℚ) (F : Finset (Index (m+1))) :
    Finset (Demands (m+2)) := (finite_piece b F).toFinset

/-- A representative is precisely a point after all differences. -/
@[simp] theorem mem_representatives {p : Demands (m+2)} :
    p ∈ representatives b F ↔ Piece b F F p := by simp [representatives]

/-- The physical Laurent monomial at an integral demand. -/
def term (p : Demands (m+2)) : QQt := monomial hd p (interior m p).data.T

/-- The physical array on one cell, after clearing the directions in
`S`. -/
def portion (F S : Finset (Index (m+1))) (p : Demands (m+2)) : QQt :=
  if Piece b F S p then term hd p else 0

/-- The binomial difference at an uncleared ray cancels every point
with a predecessor. The physical monomials have the required ratio
because both lifted exponents are linear on the cell. -/
theorem portion_difference (hL : LShaped μ lam k)
    (hf : Subdivision.Cell (project (m+1)) (objective m) F)
    {i : Index (m+1)} (hi : i ∈ F) (hn : i ∉ S) :
    difference (vector i) (physicalLabel hd k i).character (portion hd b F S) =
      portion hd b F (insert i S) := by
  funext p
  simp only [difference, portion, piece_insert hf hi hn]
  by_cases h : Piece b F S (p - vector i)
  · obtain ⟨hp, ht⟩ := h.forward hf hi hn
    have he : term hd p = (physicalLabel hd k i).character * term hd (p - vector i) := by
      rw [term, term, ← monomial_vector hd hL, mul_comm, ← monomial_add, sub_add_cancel, ht]
    simp [h, hp, he]
  · simp [h]

/-- After clearing the entire cone the total is the ordinary finite
sum of its representative monomials. -/
theorem portion_finite (F : Finset (Index (m+1))) :
    HasTotal (portion hd b F F) (∑ p ∈ representatives b F, term hd p) := by
  have hs : Function.support (portion hd b F F) ⊆ ↑(representatives b F) := by
    intro p hp
    apply (mem_representatives b).mpr
    by_contra h
    exact hp (by simp [portion, h])
  refine .finite ((representatives b F).finite_toSet.subset hs) ?_
  rw [finsum_eq_sum_of_support_subset _ hs]
  exact sum_congr rfl fun p hp => if_pos ((mem_representatives b).mp hp)

/-- Clear the remaining rays in any order. Every binomial denominator
is nonzero after the physical substitution. -/
theorem portion_total_aux (hL : LShaped μ lam k)
    (hf : Subdivision.Cell (project (m+1)) (objective m) F)
    (R : Finset (Index (m+1))) (hu : R ∪ S = F) (hdj : Disjoint R S) :
    HasTotal (portion hd b F S) ((∑ p ∈ representatives b F, term hd p) /
      ∏ i ∈ R, (1 - (physicalLabel hd k i).character)) := by
  induction R using Finset.induction_on generalizing S with
  | empty =>
    rw [empty_union] at hu
    subst S
    rw [prod_empty, div_one]
    exact portion_finite hd b F
  | @insert i R hi ih =>
    obtain ⟨hn, hdj⟩ := disjoint_insert_left.mp hdj
    have hmem : i ∈ F := hu ▸ (mem_union_left S (mem_insert_self i R))
    have hr := ih (S := insert i S) (by simp [← hu]) (disjoint_insert_right.mpr ⟨hi, hdj⟩)
    have hne := character_ne hd hL i
    apply HasTotal.clear (vector i) _ hne
    rw [portion_difference hd b hL hf hmem hn, prod_insert hi,
      ← mul_div_assoc, mul_div_mul_left _ _ hne]
    exact hr

/-- Each cell contributes one geometric denominator per ray and a
finite numerator over the half-open representatives. -/
theorem portion_total (hL : LShaped μ lam k)
    (hf : Subdivision.Cell (project (m+1)) (objective m) F) :
    HasTotal (portion hd b F ∅) (∑ p ∈ representatives b F,
      term hd p / ∏ i ∈ F, (1 - (physicalLabel hd k i).character)) := by
  rw [← sum_div]
  exact portion_total_aux hd b hL hf F (union_empty _) (disjoint_empty_right _)

end UnionCorr.Zeta.HookFan.Lattice
