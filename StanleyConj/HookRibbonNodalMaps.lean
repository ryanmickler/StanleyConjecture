import StanleyConj.HookRibbonNodalPaired

/-!
# Polynomial substitutions between the two ambient charts

Codex, *The union germ and both limit dimensions for an arbitrary hook*,
`bdd_hook_germ.md` at `52e4bc7`, §§2–3, (6)–(9). On the graph we undo
the triangular changes in order. On the matrix side we read the top
coefficients and reapply the changes in the opposite order. The two
substitutions match the parametrizations everywhere, even on the
boundary where there need not be a cyclic vector.
-/

noncomputable section

namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.Window MvPolynomial

variable {a b : ℕ} {ν lam : YoungDiagram}

/-- Conjugation and reindexing as a single algebra map. -/
def orderHom (h : Cell (hookShape a b) ≃ Fin (a+b+1)) (P : HookMat a b)
    (hP : IsUnit P) : HookMat a b →ₐ[ℂ] Matrix (Fin (a+b+1)) (Fin (a+b+1)) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ h).toAlgHom.comp
    { toFun := fun M => P * M * P⁻¹
      map_one' := by
        rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)]
      map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
      map_add' := fun M N => by rw [Matrix.mul_add, Matrix.add_mul]
      map_mul' := fun M N => by
        have hd := (Matrix.isUnit_iff_isUnit_det _).mp hP
        rw [← Matrix.mul_assoc (P * M * P⁻¹), ← Matrix.mul_assoc (P * M * P⁻¹),
          Matrix.mul_assoc (P * M), Matrix.nonsing_inv_mul _ hd, Matrix.mul_one,
          Matrix.mul_assoc P M N]
      commutes' := fun z => by
        rw [← Algebra.commutes, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).mp hP), Matrix.mul_one] }

/-- Entrywise form of the algebra map. -/
theorem orderHom_apply (h : Cell (hookShape a b) ≃ Fin (a+b+1))
    (P : HookMat a b) (hP : IsUnit P) (M : HookMat a b) :
    orderHom h P hP M = ordered h P M := rfl

/-- Evaluating a coefficient list commutes with changing basis. -/
theorem ordered_terms {n : ℕ} (h : Cell (hookShape a b) ≃ Fin (a+b+1))
    (P : HookMat a b) (hP : IsUnit P) (c : Fin n → ℂ) (M : HookMat a b) :
    orderHom h P hP (terms c M) = terms c (orderHom h P hP M) := by
  simp only [terms, map_sum, map_smul, map_pow]

/-- The top coefficient list is unchanged by conjugation and reindexing. -/
theorem ordered_top (h : Cell (hookShape a b) ≃ Fin (a+b+1))
    (P : HookMat a b) (hP : IsUnit P) (i j : ℕ) (M : HookMat a b) :
    topCoeffs i j (ordered h P M) = topCoeffs i j M := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have he : (P * M * P⁻¹).charpoly = M.charpoly :=
    charpoly_intertwine _ M P P⁻¹ rfl (Matrix.mul_nonsing_inv _ hd)
      (Matrix.nonsing_inv_mul _ hd) (by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd,
        Matrix.mul_one])
  funext k
  rw [topCoeffs, topCoeffs]
  change (Matrix.reindex h h (P * M * P⁻¹)).charpoly.coeff _ = M.charpoly.coeff _
  rw [Matrix.charpoly_reindex, he]

/-- Specialization of the polynomial characteristic coefficients. -/
theorem eval_top {σ ι : Type} [Fintype ι] [DecidableEq ι] (y : σ → ℂ)
    (i j : ℕ) (A : Family σ ι) (k : Fin i) :
    eval y (topCoeffs i j A k) = topCoeffs i j ((eval y).mapMatrix A) k := by
  rw [topCoeffs, topCoeffs, RingHom.mapMatrix_apply, Matrix.charpoly_map, Polynomial.coeff_map]

variable (ι : Skew ν lam ≃ Fin (a+b+1))

/-- Actual skew matrices in the prescribed order, before removing
the triangular changes. -/
def raw (d : Dir) : Family (GraphIdx ν lam a b) (Fin (a+b+1)) :=
  fun i j => C (skewMat ν lam d (ι.symm i) (ι.symm j)) +
    X (.inl (d, ι.symm i, ι.symm j))

/-- Free coefficients in the graph chart. -/
def graphChange (ν lam : YoungDiagram) (a b : ℕ) :
    Changes (Pol (GraphIdx ν lam a b)) a b := fun k => X (.inr (.inr k))

/-- The transformed first matrix `A=x-C(y)`. -/
def nodalA := raw ι .x - terms (graphChange ν lam a b ∘ Sum.inl) (raw ι .y)

/-- The transformed second matrix `B=y-D(A)`. -/
def nodalB := raw ι .y - terms (graphChange ν lam a b ∘ Sum.inr) (nodalA ι)

/-- Map from graph points to translated matrix points. -/
def toModel : ModelIdx a b → Pol (GraphIdx ν lam a b)
  | .inl (.A i j) => nodalA ι i j - C (yPoint ι (.A i j))
  | .inl (.B i j) => nodalB ι i j - C (yPoint ι (.B i j))
  | .inl .U => X (.inr (.inl (.inr (.inl ()))))
  | .inl .V => X (.inr (.inl (.inr (.inr ()))))
  | .inr k => graphChange ν lam a b k

/-- The entries of the original matrix point recovered from its offsets. -/
def actual (m : YCoord (a+b+1)) : Pol (ModelIdx a b) := X (.inl m) + C (yPoint ι m)

/-- First matrix before the plane changes. -/
def sourceA : Family (ModelIdx a b) (Fin (a+b+1)) := fun i j => actual ι (.A i j)

/-- Second matrix before the plane changes. -/
def sourceB : Family (ModelIdx a b) (Fin (a+b+1)) := fun i j => actual ι (.B i j)

/-- Recover the physical ordinate first, using the first nodal matrix. -/
def sourceY := sourceB ι + terms (fun i : Fin a => (X (.inr (.inr i)) : Pol (ModelIdx a b))) (sourceA ι)

/-- Recover the physical abscissa using the recovered ordinate. -/
def sourceX := sourceA ι + terms (fun j : Fin b => (X (.inr (.inl j)) : Pol (ModelIdx a b))) (sourceY ι)

/-- The two recovered physical matrices in direction order. -/
def source : Dir → Family (ModelIdx a b) (Fin (a+b+1))
  | .x => sourceX ι
  | .y => sourceY ι

/-- Map back to graph offsets, recovering the monic polynomials
from characteristic coefficients. -/
def toGraph : GraphIdx ν lam a b → Pol (ModelIdx a b)
  | .inl (d,i,j) => source ι d (ι i) (ι j) - C (skewMat ν lam d i j)
  | .inr (.inl (.inl (.inl i))) => topCoeffs a b (sourceA ι) i
  | .inr (.inl (.inl (.inr j))) => topCoeffs b a (sourceB ι) j
  | .inr (.inl (.inr (.inl _))) => X (.inl .U)
  | .inr (.inl (.inr (.inr _))) => X (.inl .V)
  | .inr (.inr k) => X (.inr k)

/-- At the graph origin both changes vanish and the transformed
matrices are the original skew shifts. -/
theorem toModel_zero (i : ModelIdx a b) : constantCoeff (toModel ι i) = 0 := by
  rw [← eval_zero]
  have hc : eval (0 : GraphIdx ν lam a b → ℂ) ∘ graphChange ν lam a b = 0 := by
    ext k
    simp [graphChange]
  have ha : (eval 0).mapMatrix (nodalA ι) = (eval 0).mapMatrix (raw ι .x) := by
    rw [nodalA, map_sub, eval_terms, ← Function.comp_assoc, hc]
    simp [terms]
  have hb : (eval 0).mapMatrix (nodalB ι) = (eval 0).mapMatrix (raw ι .y) := by
    rw [nodalB, map_sub, eval_terms, ← Function.comp_assoc, hc]
    simp [terms]
  rcases i with (⟨i,j⟩|⟨i,j⟩|⟨⟩|⟨⟩)|k
  · rw [toModel, map_sub, eval_C, sub_eq_zero]
    change (eval 0).mapMatrix (nodalA ι) i j = _
    rw [ha]
    simp [raw, yPoint, skewPair]
  · rw [toModel, map_sub, eval_C, sub_eq_zero]
    change (eval 0).mapMatrix (nodalB ι) i j = _
    rw [hb]
    simp [raw, yPoint, skewPair]
  all_goals simp [toModel, graphChange]

variable (e : Cell (hookShape a b) ≃ Skew ν lam) (P : HookMat a b)
  (r : Param a b → ℂ)

/-- Adding the shifts to the graph offsets restores the physical
matrices in the requested ordering. -/
theorem eval_raw (d : Dir) :
    (eval (graphAt e P r)).mapMatrix (raw ι d) =
      ordered (e.trans ι) P (physical r d) := by
  ext i j
  simp [raw, graphAt, ordered]

/-- The two triangular subtractions restore exactly the two nodal
multiplication matrices in the requested basis. -/
theorem eval_nodal (hu : IsUnit P) :
    (eval (graphAt e P r)).mapMatrix (nodalA ι) =
      orderHom (e.trans ι) P hu (dataOf r).matX ∧
    (eval (graphAt e P r)).mapMatrix (nodalB ι) =
      orderHom (e.trans ι) P hu (dataOf r).matY := by
  let E := orderHom (e.trans ι) P hu
  have h (d : Dir) : (eval (graphAt e P r)).mapMatrix (raw ι d) = E (physical r d) :=
    eval_raw ι e P r d
  have hc : eval (graphAt e P r) ∘ graphChange ν lam a b = changesOf r := by
    funext k
    exact eval_X _
  have hx : (eval (graphAt e P r)).mapMatrix (nodalA ι) = E (dataOf r).matX := by
    rw [nodalA, map_sub, eval_terms, h, h, ← Function.comp_assoc, hc]
    change E ((dataOf r).matX + terms (changesOf r ∘ Sum.inl) (physical r .y)) - _ = _
    rw [map_add, ordered_terms, add_sub_cancel_right]
  refine ⟨hx, ?_⟩
  rw [nodalB, map_sub, eval_terms, h, hx, ← Function.comp_assoc, hc]
  change E ((dataOf r).matY + terms (changesOf r ∘ Sum.inr) (dataOf r).matX) - _ = _
  rw [map_add, ordered_terms, add_sub_cancel_right]

/-- The substitution to the translated model matches all conjugates. -/
theorem eval_toModel (hu : IsUnit P) :
    eval (graphAt e P r) ∘ toModel ι = modelAt e ι P r := by
  obtain ⟨ha,hb⟩ := eval_nodal ι e P r hu
  funext c
  rcases c with (⟨i,j⟩|⟨i,j⟩|⟨⟩|⟨⟩)|k
  · change eval (graphAt e P r) (nodalA ι i j - C _) = _
    rw [map_sub, eval_C, show eval _ (nodalA ι i j) = _ from congrArg (fun M => M i j) ha]
    rfl
  · change eval (graphAt e P r) (nodalB ι i j - C _) = _
    rw [map_sub, eval_C, show eval _ (nodalB ι i j) = _ from congrArg (fun M => M i j) hb]
    rfl
  all_goals simp [toModel, modelAt, center, orderedPoint, yPoint, pointOf,
    graphChange, graphAt, dataOf, changesOf]

/-- The offset translation restores the matrix entries of the conjugate. -/
theorem eval_sources :
    (eval (modelAt e ι P r)).mapMatrix (sourceA ι) =
      ordered (e.trans ι) P (dataOf r).matX ∧
    (eval (modelAt e ι P r)).mapMatrix (sourceB ι) =
      ordered (e.trans ι) P (dataOf r).matY := by
  constructor <;> ext i j <;>
    simp [sourceA, sourceB, actual, modelAt, center, orderedPoint, pointOf]

/-- The coordinate changes in the reverse order restore both physical
matrices on the matrix parametrization. -/
theorem eval_source (hu : IsUnit P) (d : Dir) :
    (eval (modelAt e ι P r)).mapMatrix (source ι d) =
      ordered (e.trans ι) P (physical r d) := by
  let E := orderHom (e.trans ι) P hu
  have ha : (eval (modelAt e ι P r)).mapMatrix (sourceA ι) = E (dataOf r).matX :=
    (eval_sources ι e P r).1
  have hb : (eval (modelAt e ι P r)).mapMatrix (sourceB ι) = E (dataOf r).matY :=
    (eval_sources ι e P r).2
  have hc (k : Fin b ⊕ Fin a) :
      eval (modelAt e ι P r) (X (.inr k)) = changesOf r k := by
    simp [modelAt, center, orderedPoint]
  have hy : (eval (modelAt e ι P r)).mapMatrix (sourceY ι) = E (physical r .y) := by
    rw [sourceY, map_add, eval_terms, hb, ha]
    change _ = E ((dataOf r).matY + terms (changesOf r ∘ Sum.inr) (dataOf r).matX)
    rw [map_add, ordered_terms]
    simp only [Function.comp_def, hc, E]
  cases d with
  | y => exact hy
  | x =>
    rw [source, sourceX, map_add, eval_terms, ha, hy]
    change _ = E ((dataOf r).matX + terms (changesOf r ∘ Sum.inl) (physical r .y))
    rw [map_add, ordered_terms]
    simp only [Function.comp_def, hc, E]

/-- Recovery followed by the physical substitutions matches all graph
conjugates, with no condition on either pivot. -/
theorem eval_toGraph (hu : IsUnit P) :
    eval (modelAt e ι P r) ∘ toGraph ι = graphAt e P r := by
  obtain ⟨ha,hb⟩ := eval_sources ι e P r
  funext c
  rcases c with ⟨d,i,j⟩|(((i|j)|(u|v))|k)
  · change eval _ (source ι d (ι i) (ι j) - C _) = _
    rw [map_sub, eval_C]
    change (eval _).mapMatrix (source ι d) (ι i) (ι j) - _ = _
    rw [eval_source ι e P r hu]
    simp [ordered, graphAt]
  · change eval _ (topCoeffs _ _ (sourceA ι) i) = _
    rw [eval_top, ha, ordered_top _ _ hu, topCoeffs, Data.charpoly_matX, chi_high]
    rfl
  · change eval _ (topCoeffs _ _ (sourceB ι) j) = _
    rw [eval_top, hb, ordered_top _ _ hu, topCoeffs, Data.charpoly_matY, chi_high]
    rfl
  all_goals simp [toGraph, modelAt, center, orderedPoint, yPoint, pointOf,
    graphAt, dataOf, changesOf]

end SymFun.HookRibbon.Nodal
