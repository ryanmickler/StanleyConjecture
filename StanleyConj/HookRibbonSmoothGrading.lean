import StanleyConj.HookRibbonSmoothGradingCoords

/-!
# Independent equation characters at a smooth union point

We refine the plane and ordinary scalar grading of the actual
union tangent cone by one independent character per linear equation.
We use the coordinates of `HookRibbonSmoothGradingCoords` and the
Euler product for a coordinate ideal. The tangent space itself
is reparametrized by a weight basis. No stabilization is needed.
-/

noncomputable section
namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial

variable {μ ν lam : YoungDiagram} {m : ℕ}

/-- The smooth torus has the physical basis and one additional
character for each of the m equations. -/
abbrev SmoothBasis (m : ℕ) := TBasis ⊕ Fin m

/-- Separate the physical characters from the equation characters. -/
def smoothSplit (m : ℕ) :
    (SmoothBasis m →₀ ℤ) ≃ₗ[ℤ] (TBasis →₀ ℤ) × (Fin m →₀ ℤ) :=
  Finsupp.sumFinsuppLEquivProdFinsupp ℤ

/-- Projection to the physical plane and scalar degree. -/
def smoothPhysical (m : ℕ) : (SmoothBasis m →₀ ℤ) →+ (TBasis →₀ ℤ) :=
  (AddMonoidHom.fst _ _).comp (smoothSplit m).toLinearMap.toAddMonoidHom

/-- Keep only the independent equation characters. -/
def smoothExtra (m : ℕ) : (SmoothBasis m →₀ ℤ) →+ (Fin m →₀ ℤ) :=
  (AddMonoidHom.snd _ _).comp (smoothSplit m).toLinearMap.toAddMonoidHom

/-- Free coordinates have zero weight under every new rescaling. -/
def smoothFree (m : ℕ) (v : TBasis →₀ ℤ) : SmoothBasis m →₀ ℤ :=
  (smoothSplit m).symm (v, 0)

/-- The i-th equation has its own unit character in addition to its
physical weight, even for repeated physical weights. -/
def smoothNormal (n : Fin m → TBasis →₀ ℤ) (i : Fin m) : SmoothBasis m →₀ ℤ :=
  (smoothSplit m).symm (n i, Finsupp.single i 1)

/-- The cone is cut out by exactly twice the output size in distinct
coordinate variables. Their extra weights are the standard basis, all
other variables have zero extra weight, and the K-polynomial is the
Euler product with these same equation weights. -/
def SmoothGrading {B : TangentCoordinates μ ν lam}
    (D : ConeGrading B (SmoothBasis (2*lam.size))) : Prop :=
  lam.size = μ.size + ν.size ∧ D.physical = smoothPhysical (2*lam.size) ∧
    ∃ j : Fin (2*lam.size) ↪ B.Coord,
      B.coneIdeal = Ideal.span (Set.range fun i => X (j i)) ∧
      (∀ i, D.weight (j i) = smoothNormal (B.weight ∘ j) i) ∧
      (∀ k ∉ Set.range j, D.weight k = smoothFree _ (B.weight k)) ∧
      kPoly D.weight B.coneIdeal =
        altSumM (Finset.univ.val.map (smoothNormal (B.weight ∘ j))) delta0

/-- Construct a torus on the scheme cone at any smooth point of the
expected dimension and matching sizes. Changing coordinates respects
the original weights. The coordinate ideal is homogeneous for the
new torus because each of its variables is a weight vector. -/
theorem exists_smoothGrading_of_smoothAtDim (hs : lam.size = μ.size + ν.size)
    (h : KTT.SmoothAtDim (μ,ν,lam) (2*lam.size)) :
    ∃ (B : TangentCoordinates μ ν lam) (D : ConeGrading B (SmoothBasis (2*lam.size))),
      SmoothGrading D := by
  classical
  obtain ⟨A⟩ := TangentCoordinates.nonempty μ ν lam
  obtain ⟨W, n, b, hn, hb, hI⟩ := smooth_weight_coordinates A hs h
  let w : W → TBasis →₀ ℤ := fun j => A.weight j.1
  have hd : ∀ i, Sum.elim w n i TBasis.deg = 1 := by
    rintro (i|j)
    · exact A.degree i.1
    · exact hn j
  let B := A.changeCoords (Sum.elim w n) hd (WtCoords.basisAlgEquiv b)
    (WtCoords.basisAlgEquiv_symm_hom b hb)
  have hc : B.coneIdeal = Ideal.span (Set.range fun i : Fin (2*lam.size) =>
      X (Sum.inr i : W ⊕ Fin (2*lam.size))) :=
    (A.changeCoords_coneIdeal _ hd _ _).trans hI
  have hb0 : (⊥ : Ideal (MvPolynomial W ℂ)).map
      (rename (Sum.inl : W → W ⊕ Fin (2*lam.size))) = ⊥ :=
    bot_unique (Ideal.map_le_iff_le_comap.mpr bot_le)
  let v := (smoothFree (2*lam.size)) ∘ w
  have hbot : IsHomogeneousIdeal v (⊥ : Ideal (MvPolynomial W ℂ)) := by
    intro q hq γ
    rw [Ideal.mem_bot] at hq ⊢
    rw [hq, map_zero]
  let D : ConeGrading B (SmoothBasis (2*lam.size)) :=
    { weight := Sum.elim v (smoothNormal n)
      homogeneous := by
        have he := isHomogeneousIdeal_map_inl_sup_span _ (smoothNormal n) _ hbot
        rw [hb0, bot_sup_eq, ← hc] at he
        exact he
      physical := smoothPhysical _
      restrict_weight := by
        rintro (i|j)
        · exact congrArg Prod.fst ((smoothSplit _).apply_symm_apply (w i, 0))
        · exact congrArg Prod.fst ((smoothSplit _).apply_symm_apply (n j, Finsupp.single j 1)) }
  let j : Fin (2*lam.size) ↪ B.Coord := ⟨Sum.inr, Sum.inr_injective⟩
  refine ⟨B, D, hs, rfl, j, hc, fun _ => rfl, ?_, ?_⟩
  · rintro (i|k) hk
    · rfl
    · exact (hk ⟨k, rfl⟩).elim
  · obtain ⟨χ, hχ⟩ := D.positive
    have hv : IsPositiveGrading v := ⟨χ, fun i => hχ (Sum.inl i)⟩
    have hk : kPoly v (⊥ : Ideal (MvPolynomial W ℂ)) = delta0 := by
      funext γ
      rw [FreeAux.kPoly_bot v hv]
      by_cases hz : γ = 0 <;> simp [delta0, hz]
    have he := kPoly_map_inl_sup_span v (smoothNormal n) ⊥
    rw [hb0, bot_sup_eq, hk, ← hc] at he
    exact he

/-- A Littlewood–Richardson coefficient equal to one suffices for
the independent equation grading for arbitrary shapes. The only
smoothness input here is `StanleySmooth.Horn.smoothAtDim_of_one`. -/
theorem exists_smoothGrading (hc : _root_.lrCoeff μ ν lam = 1) :
    ∃ (B : TangentCoordinates μ ν lam) (D : ConeGrading B (SmoothBasis (2*lam.size))),
      SmoothGrading D :=
  exists_smoothGrading_of_smoothAtDim (lrCoeff_eq_one_size hc).symm
    (StanleySmooth.Horn.smoothAtDim_of_one hc)

end SymFun.HookRibbon.Characters
