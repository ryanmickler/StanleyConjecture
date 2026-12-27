import StanleyConj.HookRibbonPivotMinors

/-!
# Equations in the scheme fibre of the two hook pivots

Every entry of both products and every minor of the first excluded size
belongs to the contracted two-pivot ideal. This gives the
scheme-theoretic inclusion into the zero scheme of the equations in
`bdd_circular_heights.md` §1 (1), at `52e4bc7`. The proof uses
polynomial identities on `Yopen`. It does not use reducedness of the
fibre.
-/

noncomputable section

namespace SymFun.HookRibbon.Pivot

open Geo MvPolynomial

variable {p a b k : ℕ}

/-- The ideal of the scheme fibre, in the two matrix coordinates alone. -/
def fibreIdeal (a b : ℕ) : Ideal (MvPolynomial (NCoord (a+b+1)) ℂ) :=
  (sectionU a b ⊔ Ideal.span {X Coord.Bp}).comap (rename NCoord.toCoord)

/-- Forget both pivots of an ambient point. -/
def pair (z : YCoord p → ℂ) : NCoord p → ℂ :=
  fun i => z (omitU p (NCoord.toCoord i)).val

/-- If the value of `f` on the open germ is `U g + V h` with `h` depending
only on the matrix coordinates, then `f` vanishes on the scheme fibre. -/
theorem mem_fibreIdeal (f : MvPolynomial (NCoord (a+b+1)) ℂ)
    (g : MvPolynomial (YCoord (a+b+1)) ℂ) (h : MvPolynomial (NCoord (a+b+1)) ℂ)
    (he : ∀ z ∈ Yopen a b, aeval (pair z) f =
      z .U * aeval z g + z .V * aeval (pair z) h) :
    f ∈ fibreIdeal a b := by
  let j := fun i => (omitU (a+b+1) i).val
  let F := rename NCoord.toCoord f
  let H := X Coord.Bp * rename NCoord.toCoord h
  have hy : rename j (F - H) - X YCoord.U * g ∈ Yideal a b := by
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    simp only [F, H, aeval_rename, map_sub, _root_.map_mul, aeval_X]
    change aeval (pair z) f - z .V * aeval (pair z) h - z .U * aeval z g = 0
    rw [he z hz, add_sub_cancel_right, sub_self]
  have hu : F - H ∈ sectionU a b := by
    have hg : X YCoord.U * g ∈ Ideal.span {X YCoord.U} :=
      Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    show rename j (F - H) ∈ Yideal a b ⊔ Ideal.span {X YCoord.U}
    simpa only [sub_add_cancel] using
      (Yideal a b ⊔ Ideal.span {X YCoord.U}).add_mem
        (Ideal.mem_sup_left hy) (Ideal.mem_sup_right hg)
  have hv : H ∈ Ideal.span {X Coord.Bp} := Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  show F ∈ sectionU a b ⊔ Ideal.span {X Coord.Bp}
  simpa only [sub_add_cancel] using
    (sectionU a b ⊔ Ideal.span {X Coord.Bp}).add_mem (Ideal.mem_sup_left hu) (Ideal.mem_sup_right hv)

/-- The universal first matrix in the two-matrix polynomial ring. -/
def first (p : ℕ) : Matrix (Fin p) (Fin p) (MvPolynomial (NCoord p) ℂ) :=
  Matrix.of fun i j => X (.A i j)

/-- The universal second matrix, with `B_ji` in row `j` and column `i`. -/
def second (p : ℕ) : Matrix (Fin p) (Fin p) (MvPolynomial (NCoord p) ℂ) :=
  Matrix.of fun j i => X (.B j i)

/-- Specialization of any minor of the first matrix. -/
theorem eval_first (x : NCoord p → ℂ) (r s : Fin k → Fin p) :
    aeval x ((first p).submatrix r s).det = ((matA x).submatrix r s).det := by
  rw [AlgHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun _ _ => aeval_X x _)

/-- Specialization of any minor of the second matrix. -/
theorem eval_second (x : NCoord p → ℂ) (r s : Fin k → Fin p) :
    aeval x ((second p).submatrix r s).det = ((matB x).submatrix r s).det := by
  rw [AlgHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun _ _ => aeval_X x _)

/-- Both compositions on the universal matrices specialize to the
corresponding numerical products. -/
theorem eval_products (x : NCoord p → ℂ) (i j : Fin p) :
    aeval x ((first p * second p) i j) = (matA x * matB x) i j ∧
    aeval x ((second p * first p) i j) = (matB x * matA x) i j := by
  simp [Matrix.mul_apply, first, second, matA, matB]

/-- The entries of `AB` and `BA` lie in the contracted ideal, since
both products equal `UV` times the identity on the open germ. -/
theorem products_mem (i j : Fin (a+b+1)) :
    (first (a+b+1) * second (a+b+1)) i j ∈ fibreIdeal a b ∧ (second (a+b+1) * first (a+b+1)) i j ∈ fibreIdeal a b := by
  let g : MvPolynomial (YCoord (a+b+1)) ℂ :=
    X .V * C ((1 : Matrix (Fin (a+b+1)) (Fin (a+b+1)) ℂ) i j)
  constructor
  · apply mem_fibreIdeal _ g 0
    intro z hz
    rw [(eval_products _ _ _).1]
    change (ymatA z * ymatB z) i j = _
    rw [hz.2.1]
    simp [g, mul_assoc]
  · apply mem_fibreIdeal _ g 0
    intro z hz
    rw [(eval_products _ _ _).2]
    change (ymatB z * ymatA z) i j = _
    rw [hz.2.2.1]
    simp [g, mul_assoc]

/-- Every size-`a+1` minor of the first matrix lies in the contracted
ideal. On the open germ it equals `U` times a signed complementary minor. -/
theorem first_minor_mem (r s : Fin (a+1) → Fin (a+b+1))
    (hr : Function.Injective r) (hs : Function.Injective s) :
    ((first _).submatrix r s).det ∈ fibreIdeal a b := by
  obtain ⟨e, rfl⟩ := complete_list (l := b) (by omega) r hr
  obtain ⟨f, rfl⟩ := complete_list (l := b) (by omega) s hs
  let M := ((second _).submatrix (f ∘ Sum.inr) (e ∘ Sum.inr)).det
  let j := fun i => (omitU (a+b+1) (NCoord.toCoord i)).val
  apply mem_fibreIdeal _ (C ((-1) ^ (a+b+1) * orderFactor e f) * rename j M) 0
  intro z hz
  rw [eval_first, _root_.map_mul, aeval_C, aeval_rename, map_zero, mul_zero, add_zero]
  change ((ymatA z).submatrix _ _).det = _ * (_ * aeval (pair z) M)
  unfold M
  rw [eval_second, complementary_minor e f _ _ hz.1 hz.2.1 hz.2.2.2]
  change _ * ((matB (pair z)).submatrix (f ∘ Sum.inr) (e ∘ Sum.inr)).det = _
  simp only [Algebra.algebraMap_self_apply]
  ring

/-- Every size-`b+1` minor of the second matrix lies in the contracted
ideal. Here the complementary minor is multiplied by `V`. -/
theorem second_minor_mem (r s : Fin (b+1) → Fin (a+b+1))
    (hr : Function.Injective r) (hs : Function.Injective s) :
    ((second _).submatrix r s).det ∈ fibreIdeal a b := by
  obtain ⟨e, rfl⟩ := complete_list (l := a) (by omega) r hr
  obtain ⟨f, rfl⟩ := complete_list (l := a) (by omega) s hs
  let M := ((first _).submatrix (f ∘ Sum.inr) (e ∘ Sum.inr)).det
  apply mem_fibreIdeal _ 0 (C ((-1) ^ (a+b+1) * orderFactor e f) * M)
  intro z hz
  rw [eval_second, map_zero, mul_zero, zero_add, _root_.map_mul, aeval_C]
  change ((ymatB z).submatrix _ _).det = _
  unfold M
  rw [eval_first, complementary_minor e f _ _ hz.1 hz.2.2.1 (det_B hz)]
  change _ * ((matA (pair z)).submatrix (f ∘ Sum.inr) (e ∘ Sum.inr)).det = _
  simp only [Algebra.algebraMap_self_apply]
  ring

end SymFun.HookRibbon.Pivot
