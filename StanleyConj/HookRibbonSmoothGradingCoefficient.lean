import StanleyConj.HookRibbonSmoothGrading
import StanleyConj.HookRibbonSchurMultiplicity

/-!
# Restricting the smooth grading to independent equation characters

The torus and the enumeration of its equations are fixed before choosing
their exponents. The restriction ignores the original physical weights.
The signed Claim K factor uses the specified plane embedding. This is
the smooth counterpart of `GermGrading.restriction` and
`GermGrading.positive` in `HookRibbonGermCoefficient`.
-/

noncomputable section
namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial

variable {μ ν lam : YoungDiagram} {m : ℕ} {σ : Type}

/-- Kill the physical lattice and send the i-th equation character
to its prescribed integral exponent vector. -/
def smoothMap (r : Fin m → σ → ℤ) : (SmoothBasis m →₀ ℤ) →+ (σ → ℤ) :=
  (Finsupp.linearCombination ℤ r).toAddMonoidHom.comp (smoothExtra m)

/-- A free coordinate evaluates to the trivial character. -/
theorem smoothMap_free (r : Fin m → σ → ℤ) (v : TBasis →₀ ℤ) :
    smoothMap r (smoothFree m v) = 0 := by
  simp [smoothMap, smoothExtra, smoothFree]

/-- Each equation evaluates to its prescribed character irrespective
of the physical weights. -/
theorem smoothMap_normal (r : Fin m → σ → ℤ) (n : Fin m → TBasis →₀ ℤ) (i : Fin m) :
    smoothMap r (smoothNormal n i) = r i := by
  simp [smoothMap, smoothExtra, smoothNormal]

variable {B : TangentCoordinates μ ν lam}
  {D : ConeGrading B (SmoothBasis (2*lam.size))}

/-- The grading realizes all prescribed exponents simultaneously
on its chosen generators. All other variables have exponent zero.
The injection indexing the equations is independent of the list. -/
theorem SmoothGrading.equations (h : SmoothGrading D) :
    ∃ j : Fin (2*lam.size) ↪ B.Coord,
      B.coneIdeal = Ideal.span (Set.range fun i => X (j i)) ∧
      ∀ (τ : Type) (r : Fin (2*lam.size) → τ → ℤ),
        (∀ i, smoothMap r (D.weight (j i)) = r i) ∧
        ∀ k ∉ Set.range j, smoothMap r (D.weight k) = 0 := by
  obtain ⟨_, _, j, hj, he, hf, _⟩ := h
  refine ⟨j, hj, fun τ r => ⟨fun i => ?_, fun k hk => ?_⟩⟩
  · rw [he, smoothMap_normal]
  · rw [hf k hk, smoothMap_free]

variable [Fintype σ]

/-- Restriction of the geometric character is the product of
exactly twice the output size in independent Euler factors.
The identity permits arbitrary integral exponents. -/
theorem SmoothGrading.restriction (h : SmoothGrading D) (r : Fin (2*lam.size) → σ → ℤ) :
    restrictedCoefficient D (smoothMap r) = ∏ i, (1 - laurent (r i)) := by
  obtain ⟨hs, _, j, _, _, _, hk⟩ := h
  have hz : evaluate (smoothMap r) delta0 = 1 := by
    unfold evaluate
    rw [finsum_eq_single _ 0 (fun b hb => by simp [delta0, hb])]
    simp [delta0, laurent]
  rw [restrictedCoefficient, ite_eq_left hs]
  change evaluate (smoothMap r) (kPoly D.weight B.coneIdeal) = _
  rw [hk, evaluate_altSumM _ _ _ delta0_support_finite, hz, mul_one]
  simp only [Multiset.map_map, Function.comp_def, smoothMap_normal]
  rfl

/-- The full coefficient has in addition the signed physical
monomial of Claim K. Its field map is arbitrary. -/
theorem SmoothGrading.torusCoefficient_eq (h : SmoothGrading D)
    (φ : QQt →+* Rat σ) (r : Fin (2*lam.size) → σ → ℤ) :
    torusCoefficient D φ (smoothMap r) =
      φ (macClaimKFactor μ ν lam) * ∏ i, (1 - laurent (r i)) := by
  rw [Characters.torusCoefficient_eq, h.restriction]

/-- Every oriented assignment to the independent equations gives
positive normalization of the equivariant coefficient. There is
no sign test on the old plane weights. Zero exponents are allowed. -/
theorem SmoothGrading.positive (h : SmoothGrading D) (r : Fin (2*lam.size) → σ → ℤ)
    (hr : ∀ i, Oriented (r i)) (ι : Fin 2 ↪ σ) :
    PositiveNormalization lam.size (torusCoefficient D (planeMap ι) (smoothMap r)) := by
  apply PositiveNormalization.independent _ ι
  rw [h.restriction]
  obtain ⟨_, _, j, _, _, _, _⟩ := h
  let M := Finset.univ.val.map (smoothNormal (B.weight ∘ j))
  have ho : ∀ γ ∈ M, Oriented (smoothMap r γ) := by
    intro γ hγ
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hγ
    rw [smoothMap_normal]
    exact hr i
  have he := linear_positive_of_oriented (N := lam.size) (smoothMap r) M ho (by simp [M])
  simp only [M, Multiset.map_map, Function.comp_def, smoothMap_normal] at he
  exact he

/-- A single torus works for all exponent lists and choices of
plane axes at a multiplicity-one triple. The geometric identity
holds before imposing orientation. -/
theorem smooth_equivariant (hc : _root_.lrCoeff μ ν lam = 1) :
    ∃ (B : TangentCoordinates μ ν lam) (D : ConeGrading B (SmoothBasis (2*lam.size))),
      SmoothGrading D ∧
      ∀ (τ : Type) [Fintype τ] (r : Fin (2*lam.size) → τ → ℤ),
        restrictedCoefficient D (smoothMap r) = (∏ i, (1 - laurent (r i))) ∧
        ((∀ i, Oriented (r i)) → ∀ ι : Fin 2 ↪ τ,
          PositiveNormalization lam.size (torusCoefficient D (planeMap ι) (smoothMap r))) := by
  obtain ⟨B, D, h⟩ := exists_smoothGrading hc
  exact ⟨B, D, h, fun _ _ r => ⟨h.restriction r, h.positive r⟩⟩

variable {a b l s : ℕ}

/-- The hook binomial equals one when either residual rank vanishes.
The skew shape must have the stated edge counts, no square and the
size of the hook. -/
theorem lrCoeff_one_of_zero_rank (hle : μ ≤ lam) (hs : lam.size = μ.size + (hookShape s l).size)
    (hh : s = a + skewHEdges μ lam) (hv : l = b + skewVEdges μ lam)
    (hsq : NoSquare μ lam) (hz : a = 0 ∨ b = 0) :
    _root_.lrCoeff μ (hookShape s l) lam = 1 := by
  rw [size_hookShape] at hs
  rw [lrCoeff_hook_of_edges hle hsq (by omega) hh hv]
  rcases hz with rfl | rfl <;> simp

/-- At a hook of zero residual rank on either side the same
independent equation grading exists without any pivot, chamber
or endpoint-order hypothesis. Apply `SmoothGrading.restriction`
and `SmoothGrading.positive` to this witness. -/
theorem exists_smoothGrading_of_zero_rank (hle : μ ≤ lam)
    (hs : lam.size = μ.size + (hookShape s l).size)
    (hh : s = a + skewHEdges μ lam) (hv : l = b + skewVEdges μ lam)
    (hsq : NoSquare μ lam) (hz : a = 0 ∨ b = 0) :
    ∃ (B : TangentCoordinates μ (hookShape s l) lam)
      (D : ConeGrading B (SmoothBasis (2*lam.size))), SmoothGrading D :=
  exists_smoothGrading (lrCoeff_one_of_zero_rank hle hs hh hv hsq hz)

end SymFun.HookRibbon.Characters
