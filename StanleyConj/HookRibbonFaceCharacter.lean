import StanleyConj.HookRibbonCircular
import StanleyConj.HookRibbonCharacter
import StanleyConj.HookRibbonFaceNumerator

/-!
# The two lines of the circular complex and the matrix coordinates

Codex, `bdd_hook_circular.md`, (3)–(4), `bdd_circular_chains.md`, §1,
and `bdd_circular_facets.md`, §1, Theorem 2, at `52e4bc7` (unpublished).
We identify the two lines with all matrix coordinates, including
the exchange of colours on reversal. The torus preserves the rank
bounds in every rank, so the weight grading on the reduced variety
is homogeneous. The description of the initial ideal is stated as
`CircularSquarefreeInitial` and is a hypothesis of the results here.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset UnionCorr.Window.AidealAux

variable {p a b : ℕ}

/-- The weight of every summand of a fixed entry of a product is
constant. Thus zero products stay zero under the torus action. -/
private theorem torus_zero_prod (τ : GBasis p → ℂˣ) (A B : Matrix (Fin p) (Fin p) ℂ)
    (r s d : Fin p → Fin p → Wt p)
    (he : ∀ i j k, r i k + s k j = d i j) (h : A * B = 0) :
    (Matrix.of fun i k => (chiU (r i k) τ : ℂ) * A i k) *
      (Matrix.of fun k j => (chiU (s k j) τ : ℂ) * B k j) = 0 := by
  ext i j
  trans (chiU (d i j) τ : ℂ) * (A * B) i j
  · rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← he i j k, chiU_add, Units.val_mul, Matrix.of_apply, Matrix.of_apply]
    ring
  · simp [h]

/-- Scaling rows and columns of a matrix does not increase its rank. -/
private theorem rank_scale (A : Matrix (Fin p) (Fin p) ℂ) (r s : Fin p → ℂ) :
    (Matrix.of fun i j => r i * s j * A i j).rank ≤ A.rank := by
  have h : (Matrix.of fun i j => r i * s j * A i j) =
      Matrix.diagonal r * A * Matrix.diagonal s := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The zero products and the two rank bounds are preserved by the full
matrix torus for any matrix size. This includes both the ordinary and
residual rank sums. -/
theorem circularPair_stable (τ : GBasis p → ℂˣ) {z : NCoord p → ℂ}
    (hz : matA z * matB z = 0 ∧ matB z * matA z = 0 ∧
      (matA z).rank ≤ a ∧ (matB z).rank ≤ b) :
    let x := torusAct wN τ z
    matA x * matB x = 0 ∧ matB x * matA x = 0 ∧
      (matA x).rank ≤ a ∧ (matB x).rank ≤ b := by
  dsimp only
  obtain ⟨hab, hba, ha, hb⟩ := hz
  refine ⟨?_, ?_, le_trans ?_ ha, le_trans ?_ hb⟩
  · exact torus_zero_prod τ (matA z) (matB z) tt (fun k j => bet - tt j k)
      (fun i j => bet + row i - row j) (by intros; unfold tt; abel) hab
  · exact torus_zero_prod τ (matB z) (matA z) (fun i k => bet - tt k i) tt
      (fun i j => bet + col j - col i) (by intros; unfold tt; abel) hba
  · refine le_trans (le_of_eq ?_) (rank_scale (matA z) (fun i => chiU (row i) τ) (fun j => chiU (col j) τ))
    congr 1
    ext i j
    rw [Matrix.of_apply]
    change (chiU (row i + col j) τ : ℂ) * matA z i j = _
    rw [chiU_add, Units.val_mul]
  · refine le_trans (le_of_eq ?_) (rank_scale (matB z) (fun j => chiU (bet - col j) τ)
      (fun i => chiU (-row i) τ))
    congr 1
    ext j i
    rw [Matrix.of_apply]
    change (chiU (bet - tt i j) τ : ℂ) * matB z j i = _
    rw [show bet - tt i j = bet - col j + -row i by unfold tt; abel, chiU_add, Units.val_mul]

/-- The full torus preserves the square-zero equations and both rank
bounds of `Zset a b`. On the second matrix the two diagonal actions are
inverted and the extra scalar has weight `bet`. -/
theorem Zset_stable (τ : GBasis (a + b + 1) → ℂˣ) {z : NCoord (a + b + 1) → ℂ}
    (hz : z ∈ Zset a b) : torusAct wN τ z ∈ Zset a b :=
  circularPair_stable τ hz

/-- Homogeneity of the reduced circular-complex ideal for the matrix
weights, including the endpoint ranks. -/
theorem Zideal_homogeneous (a b : ℕ) : IsHomogeneousIdeal wN (Zideal a b) :=
  vanishingIdeal_isHomogeneous _ _ fun τ _ hz => Zset_stable τ hz

/-- Matrix entry at a site. An arrow points from the column to the row.
On the negative line reverse both indices and exchange `A` with `B`. -/
def siteCoord : Site p → NCoord p
  | .inl x => if x.col then .B x.tgt x.src else .A x.tgt x.src
  | .inr x => if x.col then .A x.tgt.rev x.src.rev else .B x.tgt.rev x.src.rev

/-- Positive arrows use the original line. Every other arrow is indexed
on the reversed line with colours exchanged. -/
def coordSite : NCoord p → Site p
  | .A i j => if h : j ≤ i then .inl ⟨(false, j, i), by simpa using h⟩
      else .inr ⟨(true, j.rev, i.rev), by
        have ht := Fin.rev_lt_rev.mpr (lt_of_not_ge h)
        exact Fin.lt_def.mp ht⟩
  | .B j i => if h : i < j then .inl ⟨(true, i, j), by simpa using h⟩
      else .inr ⟨(false, i.rev, j.rev), by
        exact Fin.le_def.mp (Fin.rev_le_rev.mpr (le_of_not_gt h))⟩

/-- The two lines exhaust the two matrices exactly once. The diagonal
belongs to the positive line for `A` and the negative line for `B`. -/
def siteEquiv : Site p ≃ NCoord p where
  toFun := siteCoord
  invFun := coordSite
  left_inv := by
    rintro (⟨⟨t,i,j⟩, h⟩ | ⟨⟨t,i,j⟩, h⟩) <;> cases t
    · have hij : i ≤ j := by simpa using h
      simp [siteCoord, coordSite, LSite.col, LSite.src, LSite.tgt, hij]
    · have hij : i < j := Fin.lt_def.mpr (by simp at h; omega)
      simp [siteCoord, coordSite, LSite.col, LSite.src, LSite.tgt, hij]
    · have hij : i ≤ j := by simpa using h
      simp [siteCoord, coordSite, LSite.col, LSite.src, LSite.tgt, not_lt.mpr hij]
    · have hij : i < j := Fin.lt_def.mpr (by simp at h; omega)
      simp [siteCoord, coordSite, LSite.col, LSite.src, LSite.tgt, not_le.mpr hij]
  right_inv := by
    rintro (⟨i,j⟩ | ⟨j,i⟩) <;> rw [coordSite] <;> split <;>
      simp [siteCoord, LSite.col, LSite.src, LSite.tgt]

/-- The signs in the two-line indexing agree with the triangular
decomposition of the matrix representation. -/
theorem siteCoord_isPlus (e : Site p) : isPlus (siteCoord e).toCoord = sitePos e := by
  rcases e with x | x <;> have hx := x.2 <;>
    change x.src.val + x.col.toNat ≤ x.tgt.val at hx <;> cases h : x.col <;>
    simp [siteCoord, h, isPlus, NCoord.toCoord] <;>
    simp [h] at hx <;> omega

section Field

variable {K : Type*} [Field K] {β : K} {X Y : Fin p → K} {g : HookVar p → K}

/-- Evaluation of a matrix weight with row characters `Yᵢ⁻¹`, column
characters `Xⱼ`, and loop character `β`. The field is any one used in
`CircularFaceIdentity`. -/
def matrixCharacter (β : K) (X Y : Fin p → K) (γ : Wt p) : K :=
  γ.prod fun v k => (match v with
    | .row i => (Y i)⁻¹
    | .col j => X j
    | .beta => β) ^ k

/-- The character of a sum of weights is the product of the characters
at any nonzero values of the nodes and the loop character. -/
theorem matrixCharacter_add (hβ : β ≠ 0) (hX : ∀ i, X i ≠ 0) (hY : ∀ i, Y i ≠ 0)
    (γ δ : Wt p) : matrixCharacter β X Y (γ + δ) =
      matrixCharacter β X Y γ * matrixCharacter β X Y δ := by
  unfold matrixCharacter
  refine Finsupp.prod_add_index' (fun _ => zpow_zero _) fun i k l => zpow_add₀ ?_ k l
  cases i
  · exact inv_ne_zero (hY _)
  · exact hX _
  · exact hβ

/-- An `A` entry has character `Mᵢⱼ = Xⱼ/Yᵢ`. -/
theorem matrixCharacter_A (β : K) (X Y : Fin p → K) (i j : Fin p) :
    matrixCharacter β X Y (wN (.A i j)) = X j / Y i := by
  unfold matrixCharacter wN
  change Finsupp.prod (tt i j) _ = _
  rw [tt, row, col, Finsupp.prod_add_index_of_disjoint]
  · simp [Finsupp.prod_single_index, div_eq_mul_inv, mul_comm]
  · simp

/-- The opposite `B` entry has character `β/Mᵢⱼ`. -/
theorem matrixCharacter_B (hβ : β ≠ 0) (hX : ∀ i, X i ≠ 0) (hY : ∀ i, Y i ≠ 0)
    (j i : Fin p) :
    matrixCharacter β X Y (wN (.B j i)) = β / (X j / Y i) := by
  apply (eq_div_iff (div_ne_zero (hX j) (hY i))).mpr
  rw [← matrixCharacter_A β X Y i j, ← matrixCharacter_add hβ hX hY]
  change matrixCharacter β X Y (bet - tt i j + tt i j) = _
  rw [sub_add_cancel]
  simp [matrixCharacter, bet, Finsupp.prod_single_index]

/-- At the universal nodes the matrix characters are exactly the
signed site characters. In particular, a negative-line monomial
is inverted once, after reversing both indices. -/
theorem matrixCharacter_siteCoord (h : Admissible g) (e : Site p) :
    matrixCharacter (g HookVar.q / g HookVar.t) (nodeXU g) (nodeYU g) (wN (siteCoord e)) =
      Shelling.signedChar sitePos siteExp g e := by
  have hB := matrixCharacter_B h.distinct.beta h.distinct.X_ne h.distinct.Y_ne
  have hrev (i : Fin p) : p - 1 - i.val = i.rev.val := by simp only [Fin.rev]; omega
  rcases e with x | x <;> have hx := x.2 <;>
    change x.src.val + x.col.toNat ≤ x.tgt.val at hx <;> cases hcol : x.col <;>
    simp only [siteCoord, siteExp, Shelling.signedChar, sitePos, hcol, hrev, Bool.false_eq_true,
      ↓reduceIte] <;> simp [hcol] at hx
  · rw [matrixCharacter_A, nodeXU_div_nodeYU h.ne_zero (Fin.le_def.mpr hx)]
  · have hlt : x.src < x.tgt := Fin.lt_def.mpr (by omega)
    rw [hB, div_eq_mul_inv, inv_div, nodeYU_div_nodeXU h.ne_zero hlt,
      beta_mul_mono_downExp h.ne_zero]
  · have hle : x.tgt.rev ≤ x.src.rev := Fin.rev_le_rev.mpr (Fin.le_def.mpr hx)
    rw [hB, nodeXU_div_nodeYU h.ne_zero hle, ← mono_upExp_div_beta h.ne_zero, inv_div]
  · have hlt : x.tgt.rev < x.src.rev := Fin.rev_lt_rev.mpr (Fin.lt_def.mpr (by omega))
    rw [matrixCharacter_A, ← nodeYU_div_nodeXU h.ne_zero hlt, inv_div]

/-- The K-polynomial of the reduced circular complex evaluated in a field,
using the full matrix weight lattice before substituting the nodes. -/
def matrixNumerator (a b : ℕ) (β : K) (X Y : Fin (a + b + 1) → K) : K :=
  ∑ᶠ γ, (kPoly wN (Zideal a b) γ : K) * matrixCharacter β X Y γ

/-- At `β = macQ / macT` over `QQt` this is the existing `nodeEval`
of the K-polynomial of `Zideal`. -/
theorem matrixNumerator_physical (a b : ℕ) (X Y : Fin (a + b + 1) → QQt) :
    matrixNumerator a b (macQ / macT) X Y = nodeEval X Y (kPoly wN (Zideal a b)) := rfl

end Field

/-- **The initial ideal of the circular complex.** There is a monomial order
for which the initial ideal of `Zideal a b` is squarefree and its faces are
precisely `circularFaces a b` in matrix coordinates. The source is Codex,
`bdd_circular_chains.md`, Theorem 2, and `bdd_circular_facets.md`, Theorem 2
(both at `52e4bc7`, unpublished).

This holds in all ranks: `pivotSquarefreeInitial_holds` in
`HookRibbonNonnegativity` proves the stronger statement for the scheme fibre
at the two pivots, and `pivotSquarefreeInitial_iff` contains this one. That
proof compares filtered dimensions and replaces the ridge criterion of the
source. -/
def CircularSquarefreeInitial (a b : ℕ) : Prop :=
  ∃ m : MonomialOrder.{0,0} (NCoord (a + b + 1)),
    SquarefreeInitial m (Zideal a b)
      ((circularFaces a b).image (Finset.map siteEquiv.toEmbedding))

/-- Any homogeneous ideal in two matrices with the given squarefree
initial faces has this face sum at every admissible list of nodes. -/
theorem SquarefreeInitial.matrix_sum {K : Type*} [Field K] {g : HookVar p → K}
    {m : MonomialOrder.{0,0} (NCoord p)}
    {I : Ideal (MvPolynomial (NCoord p) ℂ)} {Δ : Finset (Finset (Site p))}
    (hm : SquarefreeInitial m I (Δ.image (Finset.map siteEquiv.toEmbedding)))
    (hI : IsHomogeneousIdeal wN I) (h : Admissible g) :
    (∑ᶠ γ, (kPoly wN I γ : K) *
      matrixCharacter (g .q / g .t) (nodeXU g) (nodeYU g) γ) =
    ∑ S ∈ Δ, Shelling.faceTerm (Shelling.signedChar sitePos siteExp g) S := by
  rw [hm.eval_kPoly wN_positive hI
    _ Finsupp.prod_zero_index (matrixCharacter_add h.distinct.beta h.distinct.X_ne h.distinct.Y_ne),
    sum_image (Finset.map_injective _).injOn]
  refine sum_congr rfl fun S _ => ?_
  have hc : (univ \ S.map siteEquiv.toEmbedding) = (univ \ S).map siteEquiv.toEmbedding := by
    rw [Finset.map_sdiff, map_univ_equiv]
  rw [Shelling.faceTerm, hc, prod_map, prod_map, Shelling.faceTerm]
  simp only [Function.comp_apply, Equiv.toEmbedding_apply,
    show ⇑(siteEquiv (p := p)) = siteCoord from rfl, matrixCharacter_siteCoord h]

/-- Under the squarefree initial ideal input, the circular K-polynomial
is the signed-character face sum at every admissible specialization.
No permutation, parity factor or Laurent shift occurs at this step. -/
theorem CircularSquarefreeInitial.matrixNumerator_eq (hi : CircularSquarefreeInitial a b)
    {K : Type*} [Field K] {g : HookVar (a + b + 1) → K} (h : Admissible g) :
    matrixNumerator a b (g HookVar.q / g HookVar.t) (nodeXU g) (nodeYU g) =
      ∑ S ∈ circularFaces a b, Shelling.faceTerm (Shelling.signedChar sitePos siteExp g) S := by
  obtain ⟨m, hm⟩ := hi
  exact hm.matrix_sum (Zideal_homogeneous a b) h

end SymFun.HookRibbon.Circular
