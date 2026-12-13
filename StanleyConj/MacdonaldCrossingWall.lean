import StanleyConj.MacdonaldStarProjection
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# The crossing wall for any board with a full pivot row and column

*Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §1, Theorem 1, (1).
The pivot is `none` and the other boxes are labelled by E. Each remaining
row or column is labelled by its unique window box. A nonpivot box
projects to the sum of the unit vectors for its nonpivot endpoints.
This covers the complete board of Mickler, *Macdonald Littlewood-Richardson
coefficients via congruences*, `wall_factorization_2.tex`, blob
`0c766efe5fd62ec886e7a796b6f7aebf3c27cf9e`, `thm:wallfacttri`,
as well as the three-block board at any crossing box.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Wall

open Cone

/-- The incidence data needed for the projection. A window box is its
own sole endpoint after projection. No completeness condition is placed
on the rest of the board. -/
structure Board (E : Type) [DecidableEq E] where
  /-- Labels of the boxes in the pivot row or column other than the pivot. -/
  window : Finset E
  /-- Window labels of the nonpivot endpoints of a box. -/
  ends : E → Finset E
  /-- All surviving endpoints are visible in the window. -/
  subset : ∀ e, ends e ⊆ window
  /-- The window roots project to unit vectors. -/
  axis : ∀ e ∈ window, ends e = {e}

namespace Board

variable {E K : Type} [DecidableEq E] [Fintype E] [Field K]
variable (B : Board E)

/-- The projected margin at one nonpivot endpoint. -/
def amount (a : E → ℕ) (i : E) : ℕ :=
  ∑ e, if i ∈ B.ends e then a e else 0

/-- Integral projected margins, with unused coordinates padded by zeros. -/
def margins : (E → ℕ) →+ (E → ℤ) where
  toFun a i := B.amount a i
  map_zero' := by ext i; simp [amount]
  map_add' a b := by
    ext i
    simp [amount, ite_add_ite, ← sum_add_distrib]

/-- The correction in the splitting coordinate is the total on
off-window boxes. -/
def off : (E → ℕ) →+ ℕ where
  toFun a := ∑ e ∈ B.windowᶜ, a e
  map_zero' := by simp
  map_add' a b := by simp [sum_add_distrib]

/-- Nonzero margins are exactly the incident window coordinates. -/
theorem amount_ne (a : E → ℕ) (i : E) :
    B.amount a i ≠ 0 ↔ i ∈ (live a).biUnion B.ends := by
  simp only [amount, ne_eq, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    mem_biUnion, mem_live, mem_univ, forall_const, ite_eq_right_iff]
  push Not
  grind

/-- If a vector uses only window rays, projection reads it unchanged. -/
theorem amount_axis (a : E → ℕ) (ha : live a ⊆ B.window) (i : E) :
    B.amount a i = a i := by
  unfold amount
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · by_cases h : a i = 0
    · simp [h]
    · simp [B.axis i (ha (mem_live.mpr h))]
  · intro j _ hne
    by_cases h : a j = 0
    · simp [h]
    · simp [B.axis j (ha (mem_live.mpr h)), Ne.symm hne]

/-- Every integral projected margin has a unique representative in
the orthant on the window. -/
theorem window_tiling : Tiling B.margins B.window.powerset where
  down h ht := mem_powerset.mpr (h.trans (mem_powerset.mp ht))
  cover := by
    intro a
    have h : live (B.amount a) ⊆ B.window := by
      intro i hi
      obtain ⟨e, _, he⟩ := mem_biUnion.mp ((B.amount_ne a i).mp (mem_live.mp hi))
      exact B.subset e he
    refine ⟨B.amount a, mem_powerset.mpr h, ?_⟩
    ext i
    exact congrArg Int.ofNat (B.amount_axis _ h i)
  unique := by
    intro a b ha hb he
    ext i
    have h := congrFun he i
    change (B.amount a i : ℤ) = B.amount b i at h
    rw [B.amount_axis _ (mem_powerset.mp ha), B.amount_axis _ (mem_powerset.mp hb)] at h
    exact_mod_cast h

/-- Multiplicative character of the projected lattice given by window
variables. Over the wall the value at a nonpivot box is the product
of its surviving endpoint variables. -/
def character (v : E → K) (m : E → ℤ) : K := ∏ i ∈ B.window, v i ^ m i

omit [Fintype E] in
/-- The character is multiplicative for nonzero window variables. -/
theorem character_add (v : E → K) (hv : ∀ e ∈ B.window, v e ≠ 0)
    (a b : E → ℤ) : B.character v (a+b) = B.character v a * B.character v b := by
  unfold character
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i hi => zpow_add₀ (hv i hi) (a i) (b i)

/-- The rectangle rule on the projected board. -/
theorem character_ray (v : E → K) (e : E) :
    B.character v (ray B.margins e) = ∏ i ∈ B.ends e, v i := by
  unfold character
  have hf : B.window.filter (fun i => i ∈ B.ends e) = B.ends e := by
    ext i
    rw [mem_filter, and_iff_right_of_imp (fun h => B.subset e h)]
  conv_rhs => lhs; rw [← hf]
  rw [prod_filter]
  refine prod_congr rfl fun i hi => ?_
  change v i ^ (B.amount (Pi.single e 1) i : ℤ) = _
  unfold amount
  rw [sum_eq_single_of_mem e (mem_univ _)]
  · by_cases h : i ∈ B.ends e <;> simp [h]
  · intro j _ hne
    simp [hne]

/-- The number of incident nonpivot endpoints can be recovered from
the projected margins, independently of the representative. -/
theorem support_eq {a b : E → ℕ} (he : B.margins a = B.margins b)
    (hb : live b ⊆ B.window) : (live a).biUnion B.ends = live b := by
  ext i
  have h := congrFun he i
  change (B.amount a i : ℤ) = B.amount b i at h
  rw [B.amount_axis b hb] at h
  rw [← B.amount_ne, mem_live, show B.amount a i = b i by exact_mod_cast h]

/-- The restriction evaluated on the projected star. The pivot leaves
one η, each positive nonpivot margin contributes one more, and each
positive ray amount gives its geometric series. -/
def starSum (A : Finset (Finset (Option E))) (η : K) (v : E → K) : K :=
  ∑ S ∈ Cone.star A, (η * η ^ (S.biUnion B.ends).card) *
    ∏ e ∈ S, (∏ i ∈ B.ends e, v i) / (1 - ∏ i ∈ B.ends e, v i)

/-- The crossing wall formula, with the manuscript's constant. This
holds for any integral triangulation in the splitting coordinates.
All nonpivot box monomials must avoid 1. -/
theorem crossing_wall {A : Finset (Finset (Option E))}
    (hA : Tiling (liftMap B.margins B.off) A) (η : K) (v : E → K)
    (hv : ∀ e ∈ B.window, v e ≠ 0) (hne : ∀ e, (∏ i ∈ B.ends e, v i) ≠ 1) :
    B.starSum A η v = η * ∏ e ∈ B.window, (1 + η * v e / (1 - v e)) := by
  have h := hA.star.compare B.window_tiling (B.character v)
    (by simp [character]) (B.character_add v hv)
    (fun e => by rw [B.character_ray]; exact hne e)
    (fun S => η * η ^ (S.biUnion B.ends).card) (fun S => η * η ^ S.card)
    (fun _ _ _ hb he => by rw [B.support_eq he (mem_powerset.mp hb)])
  simp only [B.character_ray] at h
  unfold starSum
  rw [h, prod_one_add, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have he : (∏ e ∈ S, η * v e / (1 - v e)) =
      η ^ S.card * ∏ e ∈ S, (∏ i ∈ B.ends e, v i) / (1 - ∏ i ∈ B.ends e, v i) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun e he => by
      rw [B.axis e (mem_powerset.mp hS he), prod_singleton, mul_div_assoc]
  rw [he, mul_assoc]

/-- Incidence on the nonnegative lattice, restricted to the endpoints
of a single face. -/
def incidence (S : Finset E) :
    (S → ℕ) →ₗ[ℕ] (S.biUnion B.ends → ℕ) where
  toFun a i := ∑ e : S, if i.val ∈ B.ends e then a e else 0
  map_add' a b := by ext i; simp [← sum_add_distrib, ite_add_ite]
  map_smul' c a := by ext i; simp [mul_sum, mul_ite]

/-- Extend a vector on S by zero on all unused labels. -/
def pad (S : Finset E) (a : S → ℕ) : E → ℕ :=
  fun e => if h : e ∈ S then a ⟨e,h⟩ else 0

/-- The extension is supported on S. -/
theorem pad_subset (S : Finset E) (a : S → ℕ) : live (pad S a) ⊆ S := by
  intro e he
  by_contra hn
  exact mem_live.mp he (by simp [pad, hn])

/-- The restricted map computes the visible coordinates of projection. -/
theorem incidence_apply (S : Finset E) (a : S → ℕ) (i : S.biUnion B.ends) :
    B.incidence S a i = B.amount (pad S a) i := by
  unfold amount
  rw [← sum_subset (subset_univ S) (by intro e _ he; simp [pad, he]), ← sum_attach]
  change (∑ e : S, if i.val ∈ B.ends e then a e else 0) = _
  rw [← univ_eq_attach]
  exact sum_congr rfl fun e _ => by simp [pad, e.property]

/-- Independence of the projected rays implies injectivity even when
all unused coordinates are removed from the target. -/
theorem incidence_injective (S : Finset E) (hi : Independent B.margins S) :
    Function.Injective (B.incidence S) := by
  intro a b ha
  have he : B.margins (pad S a) = B.margins (pad S b) := by
    ext i
    change (B.amount (pad S a) i : ℤ) = B.amount (pad S b) i
    by_cases h : i ∈ S.biUnion B.ends
    · have heq := congrFun ha ⟨i,h⟩
      rw [B.incidence_apply, B.incidence_apply] at heq
      exact congrArg Int.ofNat heq
    · have hz (c : S → ℕ) : B.amount (pad S c) i = 0 := by
        by_contra hn
        obtain ⟨e, he, hmem⟩ := mem_biUnion.mp ((B.amount_ne _ _).mp hn)
        exact h (mem_biUnion.mpr ⟨e, pad_subset S c he, hmem⟩)
      rw [hz, hz]
  have heq := hi _ _ (pad_subset S a) (pad_subset S b) he
  ext e
  simpa [pad, e.property] using congrFun heq e.val

/-- The star has at most as many nonpivot edges as incident nonpivot
vertices. This justifies subtraction in the component exponent. -/
theorem card_le_ends (S : Finset E) (hi : Independent B.margins S) :
    S.card ≤ (S.biUnion B.ends).card := by
  have h := LinearMap.finrank_le_finrank_of_injective (B.incidence_injective S hi)
  simpa only [Module.finrank_pi, Fintype.card_coe] using h

/-- The coefficient of the pivot variable in the forest polynomial.
The number of forest components is incident vertices minus edges.
The vertex and edge counts include the two pivot endpoints and one
pivot edge. -/
def forestStar (A : Finset (Finset (Option E))) (η : K) (v : E → K) : K :=
  ∑ S ∈ Cone.star A, η ^ ((S.biUnion B.ends).card + 1 - S.card) *
    ∏ e ∈ S, η * (∏ i ∈ B.ends e, v i) / (1 - ∏ i ∈ B.ends e, v i)

/-- Equation (1) in the squarefree variables of the forest expansion.
The component exponent is nonnegative by integral independence. -/
theorem forestStar_eq {A : Finset (Finset (Option E))}
    (hA : Tiling (liftMap B.margins B.off) A)
    (η : K) (v : E → K)
    (hv : ∀ e ∈ B.window, v e ≠ 0) (hne : ∀ e, (∏ i ∈ B.ends e, v i) ≠ 1) :
    B.forestStar A η v = η * ∏ e ∈ B.window, (1 + η * v e / (1 - v e)) := by
  rw [← B.crossing_wall hA η v hv hne]
  refine sum_congr rfl fun S hS => ?_
  simp only [mul_div_assoc, prod_mul_distrib, prod_const]
  have hle := B.card_le_ends S (hA.star.independent S hS)
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hle.trans (Nat.le_succ _)),
    pow_succ, mul_comm _ η]

end Board

end MacdonaldFlow.Wall
