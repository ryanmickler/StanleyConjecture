import StanleyConj.HookRibbonNodalAvoid
import StanleyConj.HookRibbonNodalParametrize

/-!
# Testing the pulled-back graph on changes of the nodal basis

Codex, *The union germ and both limit dimensions for an arbitrary hook*,
`bdd_hook_germ.md` at `52e4bc7`, §3, proof of (9). We use the cyclic
graph criterion of `UnionCorr.WGA.OpenPoint` in the order of the hook
cells. The basis change in the physical plane factors into an arbitrary
conjugation and the monomial frame of the chart.
-/

noncomputable section

namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.Window UnionCorr.WGA UnionCorr.WGA.OpenPoint MvPolynomial
open scoped Matrix

variable {μ ν lam : YoungDiagram} {a b : ℕ}

/-- A matrix in the hook cell basis. -/
abbrev HookMat (a b : ℕ) := Matrix (Cell (hookShape a b)) (Cell (hookShape a b)) ℂ

/-- The two physical multiplication matrices for a parameter point. -/
def physical (r : Param a b → ℂ) : Dir → HookMat a b :=
  Orbit.coord ((dataOf r).physicalX (changesOf r)) ((dataOf r).physicalY (changesOf r))

/-- The specialized frame for the monomial orbit of the corner. -/
def monFrame (r : Param a b → ℂ) : HookMat a b :=
  Orbit.frame (physical r .x) (physical r .y) (cx b (Nat.zero_le a))

/-- Evaluating the universal monomial frame gives the frame of the
physical multiplication matrices at that parameter. -/
theorem eval_frame (r : Param a b → ℂ) :
    (eval r).mapMatrix (Orbit.frame (planeX a b) (planeY a b) (cx b (Nat.zero_le a))) =
      monFrame r := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Orbit.frame_apply, monFrame,
    Orbit.frame_apply]
  exact congrArg (fun M : HookMat a b => M i (cx b (Nat.zero_le a)))
    (show (eval r).mapMatrix (planeX a b ^ j.val.2 * planeY a b ^ j.val.1) =
        physical r .x ^ j.val.2 * physical r .y ^ j.val.1 by
      rw [_root_.map_mul, map_pow, map_pow, eval_planeX, eval_planeY]
      rfl)

/-- The frame is a unit on the orbit open. -/
theorem monFrame_unit {r : Param a b → ℂ} (hr : eval r (chartDen a b) ≠ 0) :
    IsUnit (monFrame r) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← eval_frame, ← RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr hr

/-- The map from the pulled-back coordinates to the original graph
coordinates, evaluated on the orbit open. -/
def graphFrac (y : GraphIdx ν lam a b → ℂ) : ACoord ν (hookShape a b) lam → ℂ :=
  fracPoint (blockNum (PairIdx ν lam) a b) (blockDen (PairIdx ν lam) a b) y

/-- The first block consists of unchanged matrix offsets. -/
theorem graphFrac_left (y : GraphIdx ν lam a b → ℂ)
    (hy : eval y (blockDen (PairIdx ν lam) a b) ≠ 0) (i : PairIdx ν lam) :
    graphFrac y (.inl i) = y (.inl i) := by
  rw [graphFrac, fracPoint, blockNum, Sum.elim_inl, _root_.map_mul, eval_X, mul_comm (y (.inl i)),
    inv_mul_cancel_left₀ hy]

/-- The graph chart matrices equal the physical matrices in the
specialized monomial frame. -/
theorem graphFrac_mulMat (y : GraphIdx ν lam a b → ℂ)
    (hy : eval y (blockDen (PairIdx ν lam) a b) ≠ 0) (d : Dir) :
    let r := y ∘ Sum.inr
    mulMat (hookShape a b) (graphFrac y ∘ Sum.inr) d =
      (monFrame r)⁻¹ * (physical r d * monFrame r) := by
  intro r
  rw [blockDen, eval_rename] at hy
  have hr : graphFrac y ∘ Sum.inr = Orbit.coords (planeX a b) (planeY a b)
      (cx b (Nat.zero_le a)) (eval r) := by
    funext c
    change graphFrac y (.inr c) =
      Ring.inverse (eval r (chartDen a b)) * eval r (chartNum a b c)
    rw [graphFrac, fracPoint, blockNum, Sum.elim_inr, blockDen, eval_rename,
      eval_rename, Ring.inverse_eq_inv']
  rw [hr, Orbit.mulMat_coords (planeX a b) (planeY a b) _ (eval r) ((generic a b).physical_commute (genericChanges a b))
    (isUnit_iff_ne_zero.mpr hy), eval_frame]
  cases d
  · rw [Orbit.coord, eval_planeX]; rfl
  · rw [Orbit.coord, eval_planeY]; rfl

/-- Intertwining the physical matrices by an invertible matrix gives
the orbit matrix used to test cyclicity. Its columns are the images of
the physical monomial frame under the same intertwiner. -/
theorem mvOf_frame {S : Type} [Fintype S] [DecidableEq S]
    (M : Dir → Matrix S S ℂ) (e : Cell (hookShape a b) ≃ S)
    (r : Param a b → ℂ) (T : HookMat a b)
    (ht : ∀ d, (M d).submatrix e e * T = T * physical r d) :
    ∃ v, mvOf M e v = T * monFrame r := by
  let o := cx b (Nat.zero_le a)
  let E := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  have hs (d : Dir) : SemiconjBy T (physical r d) (E (M d)) := (ht d).symm
  have hc (k : ℕ × ℕ) :
      (cellPow M k).submatrix e e * T = T * cellPow (physical r) k := by
    change E (M .x ^ k.2 * M .y ^ k.1) * T = _
    rw [_root_.map_mul, map_pow, map_pow]
    exact (((hs .x).pow_right k.2).mul_right ((hs .y).pow_right k.1)).eq.symm
  let v := (T *ᵥ Pi.single o 1) ∘ e.symm
  refine ⟨v, ?_⟩
  ext i j
  have he := congrArg (fun L : HookMat a b => (L *ᵥ Pi.single o 1) i) (hc j.val)
  simp only [← Matrix.mulVec_mulVec, Matrix.submatrix_mulVec_equiv] at he
  exact he

/-- Membership in the cyclic graph on the chart is equivalent to a
simultaneous change of basis from the two physical matrices. This
description needs neither nonzero pivots nor a spectral assumption. -/
theorem graphFrac_mem_iff (e : Cell (hookShape a b) ≃ Skew ν lam)
    (y : GraphIdx ν lam a b → ℂ) (hy : eval y (blockDen (PairIdx ν lam) a b) ≠ 0) :
    graphFrac y ∈ Aset ν (hookShape a b) lam ↔
      ∃ T : HookMat a b, IsUnit T ∧ ∀ d,
        (matAt (graphFrac y) d).submatrix e e * T = T * physical (y ∘ Sum.inr) d := by
  let r := y ∘ Sum.inr
  let F := monFrame r
  let M := matAt (graphFrac y)
  have hF : IsUnit F := monFrame_unit (by rwa [blockDen, eval_rename] at hy)
  have hd := (Matrix.isUnit_iff_isUnit_det F).mp hF
  constructor
  · rintro ⟨hcomm, ⟨v,hv⟩, hchart, hann⟩
    have hM : Commute (M .x) (M .y) := hcomm
    have hN : IsUnit (mvOf M e v) := (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (mvOf_det_ne_zero hM hchart hann e hv))
    refine ⟨mvOf M e v * F⁻¹, hN.mul (Matrix.isUnit_nonsing_inv_iff.mpr hF), fun d => ?_⟩
    apply hF.mul_right_cancel
    have h := mvOf_intertwine hM hchart hann e v d
    rw [graphFrac_mulMat y hy d] at h
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
    exact h.trans (by simp only [F, r, Matrix.mul_assoc])
  · rintro ⟨T,hT,ht⟩
    let E := Matrix.reindexAlgEquiv ℂ ℂ e.symm
    have hM : Commute (M .x) (M .y) := by
      apply E.injective
      rw [_root_.map_mul, _root_.map_mul]
      apply hT.mul_right_cancel
      have he (d : Dir) : E (M d) * T = T * physical r d := ht d
      rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, he, Matrix.mul_assoc,
        Matrix.mul_assoc (E (M .y)), he, ← Matrix.mul_assoc (E (M .y)), he,
        Matrix.mul_assoc]
      exact congrArg (T * ·) ((dataOf r).physical_commute (changesOf r))
    obtain ⟨v,hv⟩ := mvOf_frame M e r T ht
    have hdet : (mvOf M e v).det ≠ 0 := by
      rw [hv]
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hT.mul hF))
    have hi (d : Dir) : (M d).submatrix e e * mvOf M e v =
        mvOf M e v * mulMat _ (graphFrac y ∘ Sum.inr) d := by
      rw [hv, graphFrac_mulMat y hy d]
      change (M d).submatrix e e * (T * F) = T * F * (F⁻¹ * (physical r d * F))
      rw [← Matrix.mul_assoc, show (M d).submatrix e e * T = _ from ht d, Matrix.mul_assoc,
        Matrix.mul_assoc T F, ← Matrix.mul_assoc F, Matrix.mul_nonsing_inv _ hd,
        Matrix.one_mul]
    obtain ⟨hchart,hcyc,hann⟩ := chart_of_intertwine hM e hdet hi
    exact ⟨hM.eq,hcyc,hchart,hann⟩

variable (e : Cell (hookShape a b) ≃ Skew ν lam) (T : HookMat a b)

/-- The graph coordinates of a conjugate of the physical pair. The
first block subtracts the two skew shifts exactly as in `Window.matAt`. -/
def graphAt (r : Param a b → ℂ) : GraphIdx ν lam a b → ℂ :=
  Sum.elim (fun i => (T * physical r i.1 * T⁻¹) (e.symm i.2.1) (e.symm i.2.2) -
    skewMat ν lam i.1 i.2.1 i.2.2) r

/-- The cyclic locus of the pullback on the orbit open consists
exactly of the parametrized points in that open. -/
theorem graphFrac_mem_iff_graphAt (y : GraphIdx ν lam a b → ℂ)
    (hy : eval y (blockDen (PairIdx ν lam) a b) ≠ 0) :
    graphFrac y ∈ Aset ν (hookShape a b) lam ↔
      ∃ T : HookMat a b, IsUnit T ∧ y = graphAt e T (y ∘ Sum.inr) := by
  rw [graphFrac_mem_iff e y hy]
  apply exists_congr
  intro P
  refine and_congr_right fun hP => ?_
  have hd := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let r := y ∘ Sum.inr
  constructor
  · intro hi
    funext c
    rcases c with ⟨d,i,j⟩|k
    · have he : (matAt (graphFrac y) d).submatrix e e = P * physical r d * P⁻¹ := by
        rw [← show (matAt (graphFrac y) d).submatrix e e * P = P * physical r d from hi d,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
      have h := congrArg (fun L : HookMat a b => L (e.symm i) (e.symm j)) he
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, matAt, graphFrac_left y hy] at h
      change y (.inl (d,i,j)) = _ - _
      exact eq_sub_of_add_eq' h
    · rfl
  · intro he d
    have hm : (matAt (graphFrac y) d).submatrix e e = P * physical r d * P⁻¹ := by
      ext i j
      have hv := congrFun he (.inl (d,e i,e j))
      simp only [Matrix.submatrix_apply, matAt, graphFrac_left y hy, hv, graphAt,
        Sum.elim_inl, Equiv.symm_apply_apply]
      unfold r
      abel
    rw [hm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]

/-- The polynomial family of graph coordinates for a fixed basis change. -/
def graphFamily : GraphIdx ν lam a b → Pol (Param a b) :=
  Sum.elim (fun i =>
    (T.map (C (σ := Param a b)) * Orbit.coord (planeX a b) (planeY a b) i.1 *
      (T⁻¹).map (C (σ := Param a b))) (e.symm i.2.1) (e.symm i.2.2) -
        C (skewMat ν lam i.1 i.2.1 i.2.2)) X

/-- Specialization of both blocks agrees with the point parametrization. -/
theorem eval_graphFamily (r : Param a b → ℂ) :
    eval r ∘ graphFamily e T = graphAt e T r := by
  have he (M : HookMat a b) : (eval r).mapMatrix (M.map (C (σ := Param a b))) = M := by
    ext i j
    simp
  have hm (d : Dir) :
      (eval r).mapMatrix (T.map (C (σ := Param a b)) *
        Orbit.coord (planeX a b) (planeY a b) d * (T⁻¹).map (C (σ := Param a b))) =
        T * physical r d * T⁻¹ := by
    rw [_root_.map_mul, _root_.map_mul, he, he]
    cases d
    · rw [Orbit.coord, eval_planeX]; rfl
    · rw [Orbit.coord, eval_planeY]; rfl
  funext c
  rcases c with ⟨d,i,j⟩|k
  · change eval r (_ - C _) = _ - _
    rw [map_sub, eval_C]
    exact congrArg (fun M : HookMat a b => M (e.symm i) (e.symm j) - skewMat ν lam d i j)
      (hm d)
  · exact eval_X _

/-- Every equation of the contracted graph ideal vanishes on the
whole family. A polynomial identity away from the orbit determinant
extends to arbitrary parameter values since the determinant is one at zero. -/
theorem eval_graphAt (hT : IsUnit T) (f : Pol (GraphIdx ν lam a b))
    (hf : f ∈ graphIdeal ν lam a b) (r : Param a b → ℂ) : eval (graphAt e T r) f = 0 := by
  have he (s : Param a b → ℂ) : eval s (aeval (graphFamily e T) f) = eval (graphAt e T s) f := by
    rw [← eval_graphFamily]
    exact comp_aeval_apply _ (aeval s) _
  have hzero : aeval (graphFamily e T) f = 0 := by
    apply extend_polynomial (chartDen a b) _
    · intro h
      have h0 := chartDen_zero a b
      rw [h, map_zero] at h0
      exact zero_ne_one h0
    intro s hs
    rw [he]
    have hd : eval (graphAt e T s) (blockDen (PairIdx ν lam) a b) ≠ 0 := by
      rw [blockDen, eval_rename]
      exact hs
    have hcy := (graphFrac_mem_iff_graphAt e _ hd).mpr ⟨T,hT,rfl⟩
    have hz : graphFrac (graphAt e T s) ∈ zeroLocus ℂ (Aideal ν (hookShape a b) lam) := by
      rw [mem_zeroLocus_iff]
      intro g hg
      exact (mem_vanishingIdeal_iff.mp hg) _ hcy
    have hmem := (pullIdeal_point (blockNum (PairIdx ν lam) a b) _
      (Aideal ν (hookShape a b) lam) _ hd).mpr hz
    exact (mem_zeroLocus_iff.mp hmem) _ hf
  rw [← he, hzero, map_zero]

/-- Conversely a polynomial vanishing on every conjugate belongs to
the pulled-back graph ideal locally at the origin. -/
theorem graphIdeal_of_graphAt (f : Pol (GraphIdx ν lam a b))
    (hf : ∀ P : HookMat a b, IsUnit P → ∀ r, eval (graphAt e P r) f = 0) :
    ∃ u, constantCoeff u ≠ 0 ∧ u * f ∈ graphIdeal ν lam a b := by
  apply graphIdeal_of_cyclic e
  intro y hy hcy
  obtain ⟨P,hP,he⟩ := (graphFrac_mem_iff_graphAt e y hy).mp hcy
  rw [he]
  exact hf P hP _

end SymFun.HookRibbon.Nodal
