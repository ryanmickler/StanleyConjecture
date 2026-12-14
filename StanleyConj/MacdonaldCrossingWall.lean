import StanleyConj.MacdonaldStarProjection
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# The crossing wall for a board with a full pivot row and column

This module evaluates the star sum at a pivot box whose lattice row and column meet every
other row and column of the board. The result is the window product,
`MacdonaldFlow.Wall.Board.crossing_wall` and `MacdonaldFlow.Wall.Board.forestStar_eq`.

**Boards.** A board is a set of lattice boxes. The pivot box b is the label `none`, and the
other boxes are labelled by a finite set E. The window 𝒲 is the set of boxes other than b in
the row or the column of b. If the row and the column of b meet every row and column of the
board, each row or column other than those of b contains exactly one window box, and that
window box labels it. A box e outside the window has two endpoints besides those of b, its
row and its column, and ∂e (`ends e`) is the set of the two window boxes labelling them. For a
window box e, ∂e := {e}. For a set S of boxes, ∂S is the union of the sets ∂e over e ∈ S. The
structure `MacdonaldFlow.Wall.Board E` records 𝒲 and the map ∂ with ∂e ⊆ 𝒲 for every e and
∂e = {e} for e ∈ 𝒲. It imposes no further completeness condition.

**Projection.** For an amount vector a on E, the projected margin π(a)_i at a window label i
(`MacdonaldFlow.Wall.Board.amount a i`) is the total amount of the boxes e with i ∈ ∂e. The
projection π (`MacdonaldFlow.Wall.Board.margins`) sends a to its projected margins in ℤ^E. The
correction o(a) (`MacdonaldFlow.Wall.Board.off`) is the total amount on the boxes outside the
window, so that the lifted map of π and o (`MacdonaldFlow.Wall.OpenCone.liftMap`, from
`MacdonaldStarProjection`) has the splitting coordinate of the pivot as its first coordinate.
Window variables v : E → K define the character χ_v(m) := ∏_{i ∈ 𝒲} v_i^{m_i}
(`MacdonaldFlow.Wall.Board.character v`). It sends the ray of a box e to v_e := ∏_{i ∈ ∂e} v_i.
On the wall v_b = 1 this is the value of the monomial of e, by the rectangle identity
v_{(r,l)} v_b = v_{(r,l')} v_{(k,l)} for b = (k, l') and e = (r, l).

**Star sums.** Let A be a tiling of the lifted map, with star st(A). For η ∈ K the star sum
(`MacdonaldFlow.Wall.Board.starSum A η v`) is

  ∑_{S ∈ st(A)} η · η^{|∂S|} ∏_{e ∈ S} v_e/(1 − v_e).

One factor η comes from the pivot and one from each window label with a positive projected
margin. The forest form (`MacdonaldFlow.Wall.Board.forestStar A η v`) is

  ∑_{S ∈ st(A)} η^{|∂S| + 1 − |S|} ∏_{e ∈ S} η v_e/(1 − v_e).

The exponent |∂S| + 1 − |S| is the number of components c(G) of the face G = S ∪ {b} when G
is a forest, so the forest form is the coefficient of x(v_b) in the face sum
Ψ = ∑_G η^{c(G)} ∏_{e ∈ G} x(v_e) with x(v) := η v/(1 − v). By Lemma `lem:Rbstar` of the
manuscript cited below, that coefficient is the restriction of Ψ to the wall of b. This
module does not prove that identification. It proves the evaluation of the star sums.

**Main results.**

* `MacdonaldFlow.Wall.Board.crossing_wall`: if v_i ≠ 0 on the window and v_e ≠ 1 for every
  box e ≠ b, then the star sum equals η ∏_{e ∈ 𝒲} (1 + η v_e/(1 − v_e)). With η = 1 − z this
  is η ∏ Ω(v_e) with Ω(v) = (1 − z v)/(1 − v), equation (1) of the source. The parameter η is
  arbitrary.
* `MacdonaldFlow.Wall.Board.forestStar_eq`: the forest form has the same value.

The proof compares the projected star with the orthant on the window
(`MacdonaldFlow.Wall.Board.window_tiling`) by `MacdonaldFlow.Wall.OpenCone.Tiling.compare`. The
number of window labels with a positive projected margin depends only on the projected
point (`support_eq`).

**Sources.** Theorem 1, equation (1), in §1 of the note *Wall factorization on a single route
triangulation*, `bdd_route_walls.md`, on the unpushed branch `codex/bdd-circular-lattice`
(commit `b0e09dd`), for the three-block board at a crossing box. The complete n × n board is
the case of Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*
(unpublished manuscript `hidden_structure_2/wall_factorization_2.tex`, 7 December 2026, blob
`0c766efe5fd62ec886e7a796b6f7aebf3c27cf9e`), Theorem `thm:wallfacttri` and Remark
`rem:wallgeometry`. On this branch the subsection "One integral triangulation" of §3, "Wall
restrictions", in `notes/inprogress/macdonald_flow_polytope/construction_record.md` records the
Lean results.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Wall

open OpenCone

/-- The incidence data of a board with a full pivot row and column. The pivot box is not
labelled. The window 𝒲 (`window`) is the set of labels of the other boxes in the pivot row and
column, and ∂e (`ends e`) is the set of window labels of the endpoints of the box e other than
the pivot endpoints. Every element of ∂e is a window label, and a window box has itself as its
only label. No other condition is placed on the board. -/
structure Board (E : Type) [DecidableEq E] where
  /-- Labels of the boxes in the pivot row or column other than the pivot. -/
  window : Finset E
  /-- Window labels of the nonpivot endpoints of a box. -/
  ends : E → Finset E
  /-- Every label in ∂e is a window label. -/
  subset : ∀ e, ends e ⊆ window
  /-- A window box has itself as its only label, so its ray projects to a unit vector. -/
  axis : ∀ e ∈ window, ends e = {e}

namespace Board

variable {E K : Type} [DecidableEq E] [Fintype E] [Field K]
variable (B : Board E)

/-- The projected margin π(a)_i of an amount vector a at the window label i: the sum of a_e over
the boxes e with i ∈ ∂e. -/
def amount (a : E → ℕ) (i : E) : ℕ :=
  ∑ e, if i ∈ B.ends e then a e else 0

/-- The projection π of amount vectors on E to the lattice ℤ^E, sending a to its projected
margins. Coordinates that are not window labels are zero. -/
def margins : (E → ℕ) →+ (E → ℤ) where
  toFun a i := B.amount a i
  map_zero' := by ext i; simp [amount]
  map_add' a b := by
    ext i
    simp [amount, ite_add_ite, ← sum_add_distrib]

/-- The total amount o(a) on the boxes outside the window. In the splitting coordinate of the
pivot it is the correction subtracted from the pivot amount. -/
def off : (E → ℕ) →+ ℕ where
  toFun a := ∑ e ∈ B.windowᶜ, a e
  map_zero' := by simp
  map_add' a b := by simp [sum_add_distrib]

/-- The projected margin π(a)_i is nonzero exactly when i ∈ ∂e for some box e in the support
of a. -/
theorem amount_ne (a : E → ℕ) (i : E) :
    B.amount a i ≠ 0 ↔ i ∈ (live a).biUnion B.ends := by
  simp only [amount, ne_eq, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    mem_biUnion, mem_live, mem_univ, forall_const, ite_eq_right_iff]
  push Not
  grind

/-- If a is supported on the window, its projected margins equal its amounts. -/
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

/-- The family of all subsets of the window is a tiling of the projection: every projected margin
vector has exactly one representative supported on the window, namely itself. Its cone is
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

/-- The character χ_v of the projected lattice given by window variables v : E → K, sending m to
∏_{i ∈ 𝒲} v_i^{m_i}. -/
def character (v : E → K) (m : E → ℤ) : K := ∏ i ∈ B.window, v i ^ m i

omit [Fintype E] in
/-- If v_i ≠ 0 for every window label i, the character is multiplicative. -/
theorem character_add (v : E → K) (hv : ∀ e ∈ B.window, v e ≠ 0)
    (a b : E → ℤ) : B.character v (a+b) = B.character v a * B.character v b := by
  unfold character
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i hi => zpow_add₀ (hv i hi) (a i) (b i)

/-- The character χ_v sends the ray of a box e to v_e = ∏_{i ∈ ∂e} v_i. On the wall of the pivot
this is the value of the monomial of e given by the rectangle identity. -/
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

/-- If a and b have the same projected margins and b is supported on the window, then
∂(supp a) = supp b. The number of window labels with a positive margin depends only on the
projected point. -/
theorem support_eq {a b : E → ℕ} (he : B.margins a = B.margins b)
    (hb : live b ⊆ B.window) : (live a).biUnion B.ends = live b := by
  ext i
  have h := congrFun he i
  change (B.amount a i : ℤ) = B.amount b i at h
  rw [B.amount_axis b hb] at h
  rw [← B.amount_ne, mem_live, show B.amount a i = b i by exact_mod_cast h]

/-- The star sum ∑_{S ∈ st(A)} η · η^{|∂S|} ∏_{e ∈ S} v_e/(1 − v_e), where st(A) is the star of
the pivot in A, v_e = ∏_{i ∈ ∂e} v_i and ∂S is the union of the sets ∂e over e ∈ S. The factor
η comes from the pivot, each window label with a positive projected margin contributes η, and
each box of S contributes its geometric series. -/
def starSum (A : Finset (Finset (Option E))) (η : K) (v : E → K) : K :=
  ∑ S ∈ OpenCone.star A, (η * η ^ (S.biUnion B.ends).card) *
    ∏ e ∈ S, (∏ i ∈ B.ends e, v i) / (1 - ∏ i ∈ B.ends e, v i)

/-- The crossing wall formula. Let A be a tiling of the lifted map of the projection π and the
correction o, let η ∈ K be arbitrary, let v_i ≠ 0 for every window label i, and let v_e ≠ 1
for every box e other than the pivot. Then the star sum equals
η ∏_{e ∈ 𝒲} (1 + η v_e/(1 − v_e)). The star of A is a tiling of the projection by
`MacdonaldFlow.Wall.OpenCone.Tiling.star`, and `MacdonaldFlow.Wall.OpenCone.Tiling.compare`
replaces it by the orthant on the window. This is
equation (1) of Theorem 1 in §1 of the note `bdd_route_walls.md` (unpushed branch
`codex/bdd-circular-lattice`, commit `b0e09dd`). -/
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

/-- The incidence map of a face S: the ℕ-linear map from amount vectors on S to vectors on ∂S
that sends a to its projected margins at the labels in ∂S. -/
def incidence (S : Finset E) :
    (S → ℕ) →ₗ[ℕ] (S.biUnion B.ends → ℕ) where
  toFun a i := ∑ e : S, if i.val ∈ B.ends e then a e else 0
  map_add' a b := by ext i; simp [← sum_add_distrib, ite_add_ite]
  map_smul' c a := by ext i; simp [mul_sum, mul_ite]

/-- The extension of a vector on S to E by zero. -/
def pad (S : Finset E) (a : S → ℕ) : E → ℕ :=
  fun e => if h : e ∈ S then a ⟨e,h⟩ else 0

/-- The extension by zero of a vector on S is supported in S. -/
theorem pad_subset (S : Finset E) (a : S → ℕ) : live (pad S a) ⊆ S := by
  intro e he
  by_contra hn
  exact mem_live.mp he (by simp [pad, hn])

/-- The incidence map of S computes the projected margins of the extension by zero at the
labels in ∂S. -/
theorem incidence_apply (S : Finset E) (a : S → ℕ) (i : S.biUnion B.ends) :
    B.incidence S a i = B.amount (pad S a) i := by
  unfold amount
  rw [← sum_subset (subset_univ S) (by intro e _ he; simp [pad, he]), ← sum_attach]
  change (∑ e : S, if i.val ∈ B.ends e then a e else 0) = _
  rw [← univ_eq_attach]
  exact sum_congr rfl fun e _ => by simp [pad, e.property]

/-- If the rays of S are independent for the projection, the incidence map of S is injective. -/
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

/-- If the rays of S are independent for the projection, then |S| ≤ |∂S|. The incidence map is
an injective linear map from a space of dimension |S| to one of dimension |∂S|. Hence the
exponent |∂S| + 1 − |S| of the forest form is at least one. -/
theorem card_le_ends (S : Finset E) (hi : Independent B.margins S) :
    S.card ≤ (S.biUnion B.ends).card := by
  have h := LinearMap.finrank_le_finrank_of_injective (B.incidence_injective S hi)
  simpa only [Module.finrank_pi, Fintype.card_coe] using h

/-- The forest form of the star sum: ∑_{S ∈ st(A)} η^{|∂S| + 1 − |S|} ∏_{e ∈ S} η v_e/(1 − v_e).
The exponent counts the vertices of G = S ∪ {pivot}, which are the labels in ∂S and the two
pivot endpoints, minus its |S| + 1 edges. When G is a forest this is its number of
components. -/
def forestStar (A : Finset (Finset (Option E))) (η : K) (v : E → K) : K :=
  ∑ S ∈ OpenCone.star A, η ^ ((S.biUnion B.ends).card + 1 - S.card) *
    ∏ e ∈ S, η * (∏ i ∈ B.ends e, v i) / (1 - ∏ i ∈ B.ends e, v i)

/-- Equation (1) in the variables x(v_e) = η v_e/(1 − v_e) of the forest expansion. Under the
hypotheses of `crossing_wall`, the forest form equals η ∏_{e ∈ 𝒲} (1 + η v_e/(1 − v_e)). Since
|S| ≤ |∂S| by `card_le_ends`, each term equals the corresponding term of the star sum. -/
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
