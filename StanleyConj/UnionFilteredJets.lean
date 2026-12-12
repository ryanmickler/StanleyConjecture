import StanleyConj.UnionFilteredExact

/-!
# Finite jets at a complex point

The powers of the kernel of a complex point give finite-dimensional
jets of every finite module over a Noetherian algebra. The maps below
keep representatives in the original modules, so they apply to maps of
free terms that need not commute with the action on those terms.
-/

open LinearMap
namespace UnionCorr.FilteredTrace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {R M : Type*} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
variable [Module ℂ M] [IsScalarTower ℂ R M]
variable {I : Ideal R} {P Q : Submodule R M}

/-- A finite submodule modulo a submodule containing its product with
the point ideal is finite-dimensional over the residue field ℂ. -/
theorem finite_piece_of_smul_le (ε : R →ₐ[ℂ] ℂ) (hI : RingHom.ker ε = I)
    [Module.Finite R P] (h : I • P ≤ Q) : Module.Finite ℂ (Piece P Q) := by
  let π : P →ₛₗ[ε.toRingHom] Piece P Q :=
    { (project P Q).toAddHom with
      map_smul' := by
        intro r y
        change project P Q (r • y) = ε r • project P Q y
        rw [← map_smul, ← sub_eq_zero, ← map_sub, project_eq_zero]
        have hr : r - algebraMap ℂ R (ε r) ∈ I := by
          rw [← hI, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
        change r • y.val - ε r • y.val ∈ Q
        rw [← IsScalarTower.algebraMap_smul R (ε r) y.val, ← sub_smul]
        exact h (Submodule.smul_mem_smul hr y.property) }
  let : RingHomSurjective ε.toRingHom := ⟨fun c => ⟨algebraMap ℂ R c, ε.commutes c⟩⟩
  exact Module.Finite.of_surjective π (project_surjective P Q)

/-- All powers of a complex point ideal have finite-dimensional jets on
a finite module over a Noetherian algebra. Split off one graded layer
at a time, using only that the point ideal annihilates each such layer. -/
theorem finiteJets_of_point [IsNoetherianRing R] [Module.Finite R M]
    (ε : R →ₐ[ℂ] ℂ) (hI : RingHom.ker ε = I) : FiniteJets I M := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero, one_smul]
    exact finite_piece_of_smul_le ε hI le_top
  | succ n ih =>
    let P := I ^ n • (⊤ : Submodule R M)
    have h : I ^ (n+1) • (⊤ : Submodule R M) ≤ P := (I.stableFiltration ⊤).mono n
    let : Module.Finite ℂ (Piece P (I ^ (n+1) • (⊤ : Submodule R M))) :=
      finite_piece_of_smul_le ε hI ((I.stableFiltration ⊤).smul_le n)
    exact Module.Finite.of_exact (LinearMap.exact_iff.mpr (piece_exact le_top h).symm)
      (projection_surjective _ h)

/-- The complex vector space of module jets modulo the `n`th ideal power. -/
abbrev Jets (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] [Module ℂ M]
    [IsScalarTower ℂ R M] (n : ℕ) :=
  Piece (⊤ : Submodule R M) (I ^ n • (⊤ : Submodule R M))

/-- The complex-linear quotient map to the jet of order `n`. -/
def jet (I : Ideal R) (n : ℕ) : M →ₗ[ℂ] Jets I M n :=
  (project _ _).comp (LinearMap.id.codRestrict ((⊤ : Submodule R M).restrictScalars ℂ)
    (fun _ => Submodule.mem_top))

/-- Every vector in a jet is represented by a vector of the original module. -/
theorem jet_surjective (I : Ideal R) (n : ℕ) : Function.Surjective (jet (M := M) I n) := by
  intro v
  obtain ⟨y, rfl⟩ := project_surjective _ _ v
  exact ⟨y, rfl⟩

/-- The kernel of the jet projection is exactly the indicated ideal power. -/
theorem jet_eq_zero (I : Ideal R) (n : ℕ) (y : M) :
    jet I n y = 0 ↔ y ∈ I ^ n • (⊤ : Submodule R M) :=
  project_eq_zero (P := ⊤) ⟨y, Submodule.mem_top⟩

variable {N : Type*} [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N]

/-- Every base-linear map respects ideal powers and induces a map of jets.
This includes projections and inclusions for a choice of local basis. -/
def jetMap (I : Ideal R) (n : ℕ) (f : M →ₗ[R] N) : Jets I M n →ₗ[ℂ] Jets I N n :=
  onPiece (f.restrictScalars ℂ) (fun _ _ => Submodule.mem_top)
    (by
      intro y hy
      have h : (I ^ n • (⊤ : Submodule R M)).map f ≤ I ^ n • (⊤ : Submodule R N) := by
        rw [Submodule.map_smul'']
        exact Submodule.smul_mono le_rfl le_top
      exact h (Submodule.mem_map_of_mem hy))

/-- Applying a map on jets amounts to applying it to any representative. -/
theorem jetMap_jet (I : Ideal R) (n : ℕ) (f : M →ₗ[R] N) (y : M) :
    jetMap I n f (jet I n y) = jet I n (f y) := rfl

variable {ι : Type*} {x : ι → R} {w : ι → ℂ} {T : M →ₗ[ℂ] M}

/-- The complex-linear operator induced by scaling the coordinates on
a module jet. The trace of this operator defines `jetTraces`. -/
def jetOperator (hx : Ideal.span (Set.range x) = I) (hT : Scales x w T) (n : ℕ) :
    Jets I M n →ₗ[ℂ] Jets I M n :=
  onPiece T (fun _ _ => Submodule.mem_top)
    (invariant_powers hx hT (P := ⊤) (fun _ _ => Submodule.mem_top) n)

/-- The operator on jets commutes with taking the class of a representative. -/
theorem jetOperator_jet (hx : Ideal.span (Set.range x) = I) (hT : Scales x w T) (n : ℕ) (y : M) :
    jetOperator hx hT n (jet I n y) = jet I n (T y) := rfl

/-- The trace sequence is the character of the induced action on the jet spaces. -/
theorem jetTraces_eq_trace (hx : Ideal.span (Set.range x) = I) (hT : Scales x w T) (n : ℕ) :
    jetTraces hx hT n = LinearMap.trace ℂ _ (jetOperator hx hT n) := rfl

end
end UnionCorr.FilteredTrace
