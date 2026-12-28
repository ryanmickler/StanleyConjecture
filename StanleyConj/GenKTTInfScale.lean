import StanleyConj.GenKTTDisjointGraph
import StanleyConj.GenKTTConeTransport

/-!
# Horizontal scaling of centered union families

Let `p` be a chart point of `T` fixed by horizontal scaling. Scaling the coordinates centered at
`p` by their horizontal weights agrees with scaling in the original coordinates
(`restore_scale`). The ideal of the union correspondence is homogeneous for these weights, so its
equations also hold on the scaled family, over any commutative ℂ-algebra with a residue map to ℂ
(`InfPoint.scale`). `GenKTTDisjointHorizontal.lean` uses this for the horizontal equivariance in
§6 of `notes/geometric_ktt/horn_separation.md`.
-/

namespace UnionCorr.KTT

open MvPolynomial StanleySmooth.Horn Window.AidealAux

variable {T : Triple} {p : T.V → ℂ} {R : Type} [CommRing R] [Algebra ℂ R]

/-- Let `p` be fixed by horizontal scaling. Multiplying each coordinate by `c` to the power of
its horizontal weight commutes with adding `p`, because the coordinates of `p` of nonzero weight
are zero. -/
theorem restore_scale (hp : XFixedTriple p) (x : T.V → R) (c : ℂˣ) (i : T.V) :
    restore p (fun j => algebraMap ℂ R (↑(c ^ T.horizontal j) : ℂ) * x j) i =
      algebraMap ℂ R (↑(c ^ T.horizontal i) : ℂ) * restore p x i := by
  by_cases hi : T.horizontal i = 0
  · simp [restore, hi]
  · simp [restore, hp i hi]

/-- Let `p` be fixed by horizontal scaling. Horizontal scaling sends a family on the union
correspondence, in coordinates centered at `p` and with residue zero, to another such family. The
equations hold as identities in `R`, which may have nilpotent elements. -/
theorem InfPoint.scale {r : R →ₐ[ℂ] ℂ} {x : T.V → R}
    (hx : InfPoint (T.centerIdeal p) r x) (hp : XFixedTriple p) (c : ℂˣ) :
    InfPoint (T.centerIdeal p) r
      (fun i => algebraMap ℂ R (↑(c ^ T.horizontal i) : ℂ) * x i) := by
  let u := fun i => algebraMap ℂ R (↑(c ^ T.horizontal i) : ℂ) * x i
  refine Triple.infPoint_iff.mpr ⟨?_, ?_⟩
  · funext i
    simp [restore, hx.center]
  · have he : aeval (restore p u) =
        (aeval (restore p x)).comp (chartWeightScale T.w (Pi.mulSingle .e1 c)) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X, AlgHom.comp_apply, chartWeightScale, aeval_X, map_mul, aeval_C,
        aeval_X, chiU_mulSingle]
      exact restore_scale hp x c i
    intro f hf
    change aeval (restore p u) f = 0
    rw [he, AlgHom.comp_apply]
    exact (Triple.infPoint_iff.mp hx).2 _
      (chartWeightScale_preserves T.w (LinCone.unionIdeal_homogeneous _ _ _)
        (Pi.mulSingle .e1 c) hf)

end UnionCorr.KTT
