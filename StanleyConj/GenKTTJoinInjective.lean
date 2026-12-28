import StanleyConj.SmoothLagUnion

/-!
# Injectivity of the tangent projection for disjoint unions

Consider a point of the union correspondence whose output is the disjoint union of its two
inputs. `join_injective` proves that a tangent vector there with zero output component is zero.
Applied to each of the three diagrams of a triple, this makes the joint lift of tangent vectors
in `GenKTTDisjointLift.lean` injective. That gives the lower bound (3) in §2 of
`notes/geometric_ktt/horn_separation.md`.

At such a point the monomials of the output diagram form a basis of the direct sum of the two
input quotient rings. If the output is fixed to first order, differentiating this change of basis
shows that the multiplication matrices of the inputs vary by commutators with a single matrix. In
the monomial bases of the individual charts this forces both variations to vanish.
-/

open Matrix MvPolynomial
open scoped Matrix

namespace UnionCorr.KTT

open WGA ChartBasis SmoothLag

variable {ρ σ τ : YoungDiagram}

/-- A variation `v` of a chart point is zero if both multiplication matrices vary by the
commutator with one matrix `A`. The interior columns of the multiplication matrices are constant,
so every column of `A` is determined by the image of the unit. It follows that `A` commutes with
both matrices. -/
private theorem zero_of_chart_commutator {x v : ChartVar ρ → ℂ} (hx : IsChartPoint ρ x)
    (A : Matrix (Cell ρ) (Cell ρ) ℂ)
    (hA : ∀ d, tanMat ρ d v = A * mulMat ρ x d - mulMat ρ x d * A) : v = 0 := by
  have hstep (d : Dir) (c : Cell ρ) (hc : step d c.val ∈ ρ.cells) :
      A.col ⟨step d c.val, hc⟩ = mulMat ρ x d *ᵥ A.col c := by
    have h : tanMat ρ d v *ᵥ Pi.single c 1 = 0 := by
      rw [mulVec_single_one]
      funext b
      rw [col_apply, tanMat_apply, dite_eq_right (not_not.mpr hc)]
      rfl
    rw [hA, sub_mulVec, sub_eq_zero, ← mulVec_mulVec, mulMat_mulVec_single d c hc,
      ← mulVec_mulVec, mulVec_single_one, mulVec_single_one] at h
    exact h
  -- Define the origin column entrywise so that no choice of cell is needed when ρ is empty.
  let u : Cell ρ → ℂ := fun b => A b ⟨(0, 0), ρ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) b.2⟩
  have hcol (i j : ℕ) (hc : (i, j) ∈ ρ.cells) :
      A.col ⟨(i, j), hc⟩ = mulMat ρ x .x ^ j *ᵥ mulMat ρ x .y ^ i *ᵥ u := by
    induction j with
    | zero =>
      rw [pow_zero, one_mulVec]
      induction i with
      | zero =>
        rw [pow_zero, one_mulVec]
        rfl
      | succ i ih =>
        have hi := ρ.up_left_mem (Nat.le_succ i) le_rfl hc
        rw [pow_succ', ← mulVec_mulVec, ← ih hi]
        exact hstep .y ⟨(i, 0), hi⟩ hc
    | succ j ih =>
      have hj := ρ.up_left_mem le_rfl (Nat.le_succ j) hc
      rw [pow_succ', ← mulVec_mulVec, ← ih hj]
      exact hstep .x ⟨(i, j), hj⟩ hc
  have hm : A = mvOf (mulMat ρ x) (Equiv.refl _) u := by
    ext b c
    rw [mvOf, cellPow, ← mulVec_mulVec]
    exact congrFun (hcol c.val.1 c.val.2 c.property) b
  have hzero (d : Dir) : tanMat ρ d v = 0 := by
    rw [hA, sub_eq_zero, hm]
    exact (OpenPoint.mvOf_intertwine (M := mulMat ρ x) hx hx rfl (Equiv.refl _) u d).symm
  funext q
  obtain ⟨⟨d, b, c⟩, h⟩ := q
  have he : tanMat ρ d v b c = 0 := by rw [hzero, Matrix.zero_apply]
  rw [tanMat_apply, dite_eq_left h] at he
  exact he

/-- Let `t` be a tangent vector at a disjoint graph point `p` with zero output component. The
block diagonal matrices of `t`, one for each plane coordinate, are the commutators of a single
matrix `A` with the block multiplication matrices. In the input bases `A = (dP) P⁻¹`, where the
columns of `P` are the output monomials. -/
private theorem tanBlk_commutator_of_output_zero (e : Cell τ ≃ Cell ρ ⊕ Cell σ)
    {p t : TVar ρ σ τ → ℂ} (hp : p ∈ unionSet ρ σ τ)
    (ht : t ∈ tanAt (unionIdeal ρ σ τ) p) (h0 : comp3 t = 0) :
    ∃ A : Matrix (Cell ρ ⊕ Cell σ) (Cell ρ ⊕ Cell σ) ℂ,
      ∀ d, tanBlk t d = A * blk p d - blk p d * A := by
  let P := PT e p
  let Q := P⁻¹
  let D := Q * IdealMatch.dMat p t (PT e (X : TVar ρ σ τ → MvPolynomial (TVar ρ σ τ) ℂ))
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr (det_PT_ne_zero e hp)
  have hPQ : P * Q = 1 := Matrix.mul_nonsing_inv P hu
  have hQP : Q * P = 1 := Matrix.nonsing_inv_mul P hu
  let E := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  refine ⟨E.symm (P * D * Q), fun d => ?_⟩
  let M := mulMat τ (comp3 p) d
  have hB : E (blk p d) = P * M * Q := by
    have h : E (blk p d) * P = P * M := sub_eq_zero.mp (ET_eq_zero e hp d)
    rw [← h, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  have hg : Q * E (tanBlk t d) * P = D * M - M * D := by
    have h := tanMat_lam_eq_gauge e hp ht d
    rw [h0, map_zero, ← add_sub_assoc, eq_comm, sub_eq_zero] at h
    exact eq_sub_of_add_eq h
  apply E.injective
  rw [map_sub, map_mul E, map_mul E, AlgEquiv.apply_symm_apply, hB,
    conj_mul_conj hQP, conj_mul_conj hQP, ← Matrix.sub_mul, ← Matrix.mul_sub, ← hg,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, Matrix.mul_assoc,
    hPQ, Matrix.mul_one]

/-- Let `|τ| = |ρ| + |σ|`, and let `z` be the disjoint union of `x` and `y`. If the vector `(v,
w, 0)` is tangent at `(x, y, z)` to the reduced union correspondence of `(ρ, σ; τ)`, then `v = 0`
and `w = 0`. Either input diagram may be empty. -/
theorem join_injective {ρ σ τ : YoungDiagram} (hs : τ.size = ρ.size + σ.size)
    {x : ChartVar ρ → ℂ} {y : ChartVar σ → ℂ} {z : ChartVar τ → ℂ}
    (hz : Sum.elim x (Sum.elim y z) ∈ unionSet ρ σ τ)
    {v : ChartVar ρ → ℂ} {w : ChartVar σ → ℂ}
    (hv : Sum.elim v (Sum.elim w 0) ∈ tanAt (unionIdeal ρ σ τ) (Sum.elim x (Sum.elim y z))) :
    v = 0 ∧ w = 0 := by
  have hcard : Fintype.card (Cell τ) = Fintype.card (Cell ρ ⊕ Cell σ) := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    exact hs
  obtain ⟨A, hA⟩ := tanBlk_commutator_of_output_zero (Fintype.equivOfCardEq hcard) hz hv rfl
  rw [← Matrix.fromBlocks_toBlocks A] at hA
  simp only [tanBlk, blk, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_sub',
    Matrix.fromBlocks_inj] at hA
  exact ⟨zero_of_chart_commutator hz.1 A.toBlocks₁₁ (fun d => (hA d).1),
    zero_of_chart_commutator hz.2.1 A.toBlocks₂₂ (fun d => (hA d).2.2.2)⟩

end UnionCorr.KTT
