import StanleyConj.HookRibbonConeSmooth
import StanleyConj.GenConeCoords
import StanleyConj.GenKPolyLinear
import StanleyConj.UnionTangentCoordsChange
import StanleyConj.SmoothLagLocal
import Mathlib.LinearAlgebra.Matrix.Dual
/-!
# Weight coordinates for the linear equations of a smooth union cone

Starting with the smoothness conclusion of
`notes/stanley_8_5/smoothness_and_8_5.md`, §§3–4 at `f339ee6`,
we work in the ambient tangent space. The degree-one equations identify
with the annihilator of the linear cone. We extend a weight basis of
this annihilator to ambient coordinates, as in `GenConeCoords`.
The resulting coordinate ideal is a scheme equality.
-/

noncomputable section
namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial Module

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {μ ν lam : YoungDiagram} {N : ℕ}

/-- A basis of the linear forms in the ideal of a vector space V has
size equal to its codimension. This counts independent equations, even
when several of them have the same physical character. -/
theorem smooth_equation_count (V : Submodule ℂ (ι → ℂ))
    (I : Ideal (MvPolynomial ι ℂ)) (hI : ∀ f, f ∈ I ↔ ∀ z ∈ V, eval z f = 0)
    (e : Fin N → ι → ℂ) (he : ∀ i, WtCoords.linForm (e i) ∈ I)
    (hi : LinearIndependent ℂ e)
    (hs : ∀ c, WtCoords.linForm c ∈ I → c ∈ Submodule.span ℂ (Set.range e)) :
    finrank ℂ V + N = Fintype.card ι := by
  let δ := dotProductEquiv ℂ ι
  have mem (c : ι → ℂ) : δ c ∈ V.dualAnnihilator ↔ WtCoords.linForm c ∈ I := by
    rw [Submodule.mem_dualAnnihilator, hI]
    have ev (z : ι → ℂ) : eval z (WtCoords.linForm c) = δ c z := by
      change _ = c ⬝ᵥ z
      simp [WtCoords.linForm, dotProduct]
    simp only [ev]
  have h : (Submodule.span ℂ (Set.range e)).map δ.toLinearMap = V.dualAnnihilator := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (mem _).mpr (he i)
    · intro φ hφ
      obtain ⟨c, rfl⟩ := δ.surjective φ
      exact ⟨c, hs _ ((mem _).mp hφ), rfl⟩
  have hc := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [← h, δ.finrank_map_eq, finrank_span_eq_card hi, Fintype.card_fin, finrank_pi] at hc
  exact hc

/-- In the coordinates dual to a basis extending the linear equations,
the ideal of the vector space equals the span of the equation variables.
This uses generation by the linear forms vanishing on V. -/
theorem smooth_coordinate_ideal {H : Type} [Fintype H] [DecidableEq H]
    (V : Submodule ℂ (ι → ℂ)) (I : Ideal (MvPolynomial ι ℂ))
    (hI : ∀ f, f ∈ I ↔ ∀ z ∈ V, eval z f = 0)
    (e : Fin N → ι → ℂ) (he : ∀ i, WtCoords.linForm (e i) ∈ I)
    (hs : ∀ c, WtCoords.linForm c ∈ I → c ∈ Submodule.span ℂ (Set.range e))
    (b : Basis (H ⊕ Fin N) ℂ (ι → ℂ)) (hb : ∀ i, b (.inr i) = e i) :
    I.map (WtCoords.basisAlgEquiv b).symm.toAlgHom =
      Ideal.span (Set.range fun i : Fin N => X (Sum.inr i)) := by
  have hspan : I = Ideal.span (Set.range fun i => WtCoords.linForm (e i)) := by
    apply le_antisymm
    · intro f hf
      refine (Ideal.span_le.mpr ?_ : Ideal.span
        {ℓ : MvPolynomial ι ℂ | ℓ.IsHomogeneous 1 ∧ ∀ z ∈ V, eval z ℓ = 0} ≤ _)
        (SmoothLag.mem_span_linForms_of_vanishing V ((hI f).mp hf))
      rintro ℓ ⟨hℓ, hz⟩
      rw [← ConeCoords.linForm_coeffVec hℓ]
      exact ConeCoords.linForm_mem_span e (hs _ (by
        rw [ConeCoords.linForm_coeffVec hℓ]; exact (hI ℓ).mpr hz))
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact he i
  rw [hspan, Ideal.map_span, ← Set.range_comp]
  congr 2
  funext i
  change (WtCoords.basisAlgEquiv b).symm (WtCoords.linForm (e i)) = _
  rw [← hb, ← WtCoords.basisAlgEquiv_X, AlgEquiv.symm_apply_apply]

/-- At matching sizes and a smooth point of dimension twice the
output size, the actual tangent cone has exactly that many independent
linear equations. They form a block of physical weight coordinates,
and the other coordinates are free. -/
theorem smooth_weight_coordinates (A : TangentCoordinates μ ν lam)
    (hs : lam.size = μ.size + ν.size)
    (h : KTT.SmoothAtDim (μ,ν,lam) (2*lam.size)) :
    ∃ (W : Finset A.Coord) (n : Fin (2*lam.size) → TBasis →₀ ℤ)
      (b : Basis (W ⊕ Fin (2*lam.size)) ℂ (A.Coord → ℂ)),
      (∀ k, n k .deg = 1) ∧
      (∀ i, b i ∈ WGA.wtPiece A.weight (Sum.elim (fun j : W => A.weight j.1) n i)) ∧
      A.coneIdeal.map (WtCoords.basisAlgEquiv b).symm.toAlgHom =
        Ideal.span (Set.range fun k : Fin (2*lam.size) => X (Sum.inr k)) := by
  classical
  obtain ⟨φ, hφ⟩ := linear_of_smoothAtDim A h
  obtain ⟨T, hi, hI⟩ := StanleySmooth.exists_linMap_inj_of_linearIso φ hφ
  obtain ⟨N, e, n, he, hw, hli, hsp⟩ :=
    WtCoords.exists_linear_wtBasis A.weight A.coneIdeal A.homogeneous
  have hc := smooth_equation_count (LinearMap.range T) _ hI e he hli hsp
  rw [LinearMap.finrank_range_of_inj hi, Module.finrank_fin_fun, ambient_card A hs] at hc
  have hn : N = 2*lam.size := by omega
  subst N
  obtain ⟨W, b₀, hbe, hbW⟩ := WtCoords.exists_basis_extend e hli
  let b := b₀.reindex (Equiv.sumComm _ _)
  have hbk (k : Fin (2*lam.size)) : b (Sum.inr k) = e k := by
    unfold b
    rw [Basis.reindex_apply]
    exact hbe k
  refine ⟨W, n, b, ?_, ?_, smooth_coordinate_ideal _ _ hI e he hsp b hbk⟩
  · intro k
    obtain ⟨j, hj⟩ : ∃ j, e k j ≠ 0 := by
      by_contra! hz
      exact hli.ne_zero k (funext hz)
    have eq : A.weight j = n k := by
      by_contra ne
      exact hj (hw k j ne)
    rw [← eq, A.degree]
  · rintro (j|k)
    · have hbj : b (Sum.inl j) = Pi.single j.val 1 := by
        unfold b
        rw [Basis.reindex_apply]
        exact hbW j
      rw [hbj]
      intro i hi
      have hij : i ≠ j.val := fun eq => hi (by rw [eq]; rfl)
      simp [hij]
    · rw [hbk]
      exact hw k

end SymFun.HookRibbon.Characters
