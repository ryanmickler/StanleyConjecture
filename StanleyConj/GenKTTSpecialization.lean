import StanleyConj.GenKTTIncidence

/-!
# Tangent dimension at collision

The separated points in Section 2, equation (3) of `notes/geometric_ktt/horn_separation.md` are
fixed by horizontal scaling. We prove that the tangent space of the reduced union at any chart point
fixed by horizontal scaling has dimension at most that at the monomial point. To prove (3) it is
therefore enough to find sufficiently many independent tangent vectors at one separated point.

Vertical scaling contracts such a point to the monomial point, and the tangent dimension does not
decrease along the contraction. The dimension at the limit is compared by a Jacobian determinant.
-/

open Geo MvPolynomial Module Filter Topology
noncomputable section
namespace UnionCorr.KTT

open WGA StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flow Window.AidealAux

variable {σ : Type} [Fintype σ]

/-- If a scaling of the coordinates maps a set S into itself, the tangent space
of the vanishing ideal of S at a point has dimension at most that at the scaled
point. -/
theorem finrank_scale_le {S : Set (σ → ℂ)} {c : σ → ℂˣ}
    (h : Set.MapsTo (scale c) S S) (x : σ → ℂ) :
    finrank ℂ (tanAt (vanishingIdeal ℂ S) x) ≤
      finrank ℂ (tanAt (vanishingIdeal ℂ S) (scale c x)) := by
  classical
  let F : (σ → ℂ) →ₗ[ℂ] (σ → ℂ) :=
    { toFun := scale c
      map_add' := by intro u v; funext i; simp [scale, mul_add]
      map_smul' := by intro a u; funext i; simp [scale, mul_left_comm] }
  have ht : ∀ v ∈ tanAt (vanishingIdeal ℂ S) x,
      F v ∈ tanAt (vanishingIdeal ℂ S) (scale c x) := by
    intro v hv
    apply mem_tanAt.mpr
    intro f hf
    have hh : aeval (substScale c) f ∈ vanishingIdeal ℂ S := by
      rw [mem_vanishingIdeal_iff]
      intro z hz
      rw [aeval_eq_eval, eval_scale, ← aeval_eq_eval]
      exact mem_vanishingIdeal_iff.mp hf _ (h hz)
    let H : σ → MvPolynomial σ ℂ := fun i => C (v i)
    have hv' : eval x (along H (aeval (substScale c) f)) = 0 := by
      rw [eval_along, show eval x ∘ H = v by funext i; simp [H]]
      exact mem_tanAt.mp hv _ hh
    rw [along_scale, eval_scale, eval_along] at hv'
    have he : eval (scale c x) ∘ conjugate c H = F v := by
      funext i
      simp [conjugate, H, F, scale]
    rwa [he] at hv'
  have inj : Function.Injective (F.restrict ht) := by
    intro u v huv
    have h' : scale c u.val = scale c v.val := congrArg Subtype.val huv
    exact Subtype.ext (by simpa [scale_cancel] using congrArg (scale c⁻¹) h')
  exact LinearMap.finrank_le_finrank_of_injective inj

/-- A chart coordinate of horizontal weight zero has positive vertical weight.
Its border monomial lies in the same column as its row index and outside the
diagram, hence above it. -/
theorem chart_vertical_positive {ρ : YoungDiagram} (v : ChartVar ρ)
    (hx : chartWt ρ v .e1 = 0) : 0 < chartWt ρ v .e2 := by
  obtain ⟨⟨d, ⟨b, hb⟩, ⟨c, _⟩⟩, hs⟩ := v
  by_contra! h
  apply hs
  apply ρ.isLowerSet _ hb
  cases d <;> simp [chartWt, cellWt, dirWt] at hx h <;>
    exact Prod.mk_le_mk.mpr (by simp; omega)

variable {μ ν lam : YoungDiagram}

/-- At a chart point z fixed by horizontal scaling, the tangent space of the
reduced union has dimension at most that at the monomial point. No hypothesis
places z on the union. The proof contracts z to the monomial point by vertical
scaling, under which the coordinates of z have positive weight. -/
theorem finrank_fixed_le_origin {z : TVar μ ν lam → ℂ} (hz : XFixedTriple z) :
    finrank ℂ (tanAt (unionIdeal μ ν lam) z) ≤ finrank ℂ (tanAt (unionIdeal μ ν lam) 0) := by
  classical
  let w (i : TVar μ ν lam) := wT μ ν lam i .e2
  have pos (i : TVar μ ν lam) (hi : z i ≠ 0) : 0 < w i := by
    have h : wT μ ν lam i .e1 = 0 := by_contra fun h => hi (hz i h)
    rcases i with i | i | i <;> exact chart_vertical_positive i h
  let P (a : ℂ) (i : TVar μ ν lam) := a ^ (w i).toNat * z i
  have hc : Continuous P := by
    apply continuous_pi
    intro i
    exact (continuous_id.pow _).mul continuous_const
  have h0 : P 0 = 0 := by
    funext i
    by_cases hi : z i = 0
    · simp [P, hi]
    · simp [P, pos i hi]
  obtain ⟨d, hd, test⟩ := exists_tanAt_finrank_le (unionIdeal μ ν lam) 0
  have hne : ∃ a : ℂ, a ≠ 0 ∧ eval (P a) d ≠ 0 := by
    by_contra! h
    have hmem : P 0 ∈ {y | eval y d = (0 : ℂ)} := by
      apply IsClosed.mem_of_tendsto (isClosed_eq (MvPolynomial.continuous_eval d) continuous_const)
        (show Tendsto P (𝓝[≠] 0) (𝓝 (P 0)) from hc.continuousAt.continuousWithinAt)
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact h a ha
    rw [h0] at hmem
    exact one_ne_zero (hd.symm.trans hmem)
  obtain ⟨a, ha, hda⟩ := hne
  let u := Units.mk0 a ha
  let c := fun i => u ^ w i
  have hs : Set.MapsTo (scale c) (unionSet μ ν lam) (unionSet μ ν lam) := by
    intro p hp
    have he : scale c p = torusAct (wT μ ν lam) (Pi.mulSingle .e2 u) p := by
      funext i
      simp only [scale, c, w, torusAct, chiU_mulSingle]
    rw [he]
    exact LinCone.unionSet_torusAct _ hp
  have he : P a = scale c z := by
    funext i
    by_cases hi : z i = 0
    · simp [P, scale, hi]
    · have hw : w i = ((w i).toNat : ℤ) := (Int.toNat_of_nonneg (pos i hi).le).symm
      change a ^ (w i).toNat * z i = ((u ^ w i : ℂˣ) : ℂ) * z i
      conv_rhs => rw [hw, zpow_natCast, Units.val_pow_eq_pow_val]
      rfl
  rw [he] at hda
  exact (finrank_scale_le hs z).trans (test _ hda)

end UnionCorr.KTT
