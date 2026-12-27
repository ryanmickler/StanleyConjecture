import StanleyConj.HookRibbonInitialRankFactors

/-!
# Testing the saturated chart by a factorization

Codex, `bdd_circular_facets.md` §2, proof of Lemma 3 at 52e4bc7
(unpublished). Polynomial substitutions with rank-r factors on the
window and nonsingular constant pivot kill every member of the saturated
ideal. The other entries may be arbitrary.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset Matrix MvPolynomial

variable {p r : ℕ} {R T : Type} [CommRing R] [CommRing T]

/-- The cleared complement commutes with coefficient change. -/
theorem map_schurError (φ : R →+* T) (A : Matrix (Fin p) (Fin p) R)
    (P Q : Fin r → Fin p) (i j : Fin p) :
    φ (schurError A P Q i j) = schurError (φ.mapMatrix A) P Q i j := by
  rw [schurError,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,φ.map_det]
  have he : ∀ (i j : Fin r), φ ((A.submatrix P Q).adjugate i j) =
      ((φ.mapMatrix A).submatrix P Q).adjugate i j :=
    fun i j => congrArg (fun M => M i j) (φ.map_adjugate (A.submatrix P Q))
  simp only [schurError,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,map_sum,map_mul,he]
  rfl

namespace RankWindow

variable (W : RankWindow p) {E K : Type} [Field K]
  {A : Matrix (Fin p) (Fin p) R} {φ : R →+* MvPolynomial E K}

/-- A point given by rank-r factors with constant pivot blocks
equal to the identity kills the entire saturation. -/
theorem relations_zero
    (U : Matrix (Fin p) (Fin W.r) (MvPolynomial E K))
    (V : Matrix (Fin W.r) (Fin p) (MvPolynomial E K))
    (h : ∀ i j : Fin p, i.val < W.rows → W.l ≤ j.val ∧ j.val < W.cols → φ (A i j) = (U*V) i j)
    (hu : constantCoeff.mapMatrix (U.submatrix W.prow id) = 1)
    (hv : constantCoeff.mapMatrix (V.submatrix id W.pcol) = 1)
    {f : R} (hf : f ∈ W.relations A) : φ f = 0 := by
  have hr (i) : (W.prow i).val < W.rows := i.isLt.trans_le W.pr
  have hc (j) : W.l ≤ (W.pcol j).val ∧ (W.pcol j).val < W.cols :=
    ⟨Nat.le_add_right _ _,(Nat.add_lt_add_left j.isLt _).trans_le W.pc⟩
  have he : φ.mapMatrix (A.submatrix W.prow W.pcol) =
      U.submatrix W.prow id * V.submatrix id W.pcol := by
    ext i j : 1
    exact h _ _ (hr i) (hc j)
  have hn : φ (W.pivot A) ≠ 0 := by
    intro hz
    have he' := congrArg (constantCoeff (σ := E) (R := K)) hz
    rw [pivot,φ.map_det,he,RingHom.map_det,map_mul,hu,hv,Matrix.one_mul,det_one,map_zero] at he'
    exact one_ne_zero he'
  have hz : W.errors A ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩,hij,rfl⟩
    obtain ⟨⟨_,hi⟩,hj,hj'⟩ := (mem_filter.mp hij).2
    have hjc : W.l ≤ j.val ∧ j.val < W.cols := ⟨le_trans (Nat.le_add_right _ _) hj,hj'⟩
    change φ (W.errorAt A (i,j)) = 0
    rw [errorAt,map_schurError]
    exact schurError_factor _ _ _ U V _ _ (h _ _ hi hjc)
      (fun b => h _ _ hi (hc b)) (fun a => h _ _ (hr a) hjc)
      (fun a b => h _ _ (hr a) (hc b))
  obtain ⟨n,hh⟩ := hf
  have hzero := RingHom.mem_ker.mp (hz hh)
  rw [map_mul,map_pow] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hn)

end RankWindow

end SymFun.HookRibbon.Circular
