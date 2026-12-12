import StanleyConj.UnionFilteredJets
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Characters of the jets of a free module

Choose any basis over the local ring. By cyclicity of trace each diagonal
entry contributes a scalar times the trace of the base jet. Only its value
at the point contributes, since a coefficient in the point ideal raises
the filtration and gives a nilpotent operator on a finite jet. Thus the
scalar is the trace on the closed fibre, even for a moving basis.
-/

open LinearMap
namespace UnionCorr.FilteredTrace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] [Algebra ℂ R] {I : Ideal R}
variable {ι : Type*} {x : ι → R} {w : ι → ℂ} {b : R →ₐ[ℂ] R}

/-- A base-ring jet vanishes exactly on the corresponding ideal power. -/
theorem jet_ring_eq_zero (I : Ideal R) (n : ℕ) (a : R) :
    jet I n a = 0 ↔ a ∈ I ^ n := by
  rw [jet_eq_zero]
  change a ∈ I ^ n * ⊤ ↔ _
  rw [Ideal.mul_top]

/-- An operator sending each power of the ideal into the next power
is nilpotent on every jet. Its `n`th power vanishes on the `n`th jet. -/
theorem jet_nilpotent_of_raises {n : ℕ} (L : Jets I R n →ₗ[ℂ] Jets I R n)
    (hL : ∀ k : ℕ, ∀ r ∈ I ^ k, ∃ s ∈ I ^ (k+1), L (jet I n r) = jet I n s) :
    IsNilpotent L := by
  use n
  apply LinearMap.ext
  intro v
  obtain ⟨r, rfl⟩ := jet_surjective I n v
  have hp (k : ℕ) : ∃ s ∈ I ^ k, (L ^ k) (jet I n r) = jet I n s := by
    induction k with
    | zero => exact ⟨r, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨s, hs, he⟩ := ih
      obtain ⟨u, hu, he'⟩ := hL k s hs
      exact ⟨u, hu, by rw [pow_succ', Module.End.mul_apply, he, he']⟩
  obtain ⟨s, hs, he⟩ := hp n
  exact he.trans ((jet_ring_eq_zero I n s).mpr hs)

/-- The trace of the base action followed by multiplication by a local
function depends on that function only through its value at the point.
The difference of the two operators raises ideal order. -/
theorem trace_baseJet_mul (ε : R →ₐ[ℂ] ℂ) (hI : RingHom.ker ε = I)
    (hx : Ideal.span (Set.range x) = I) (hb : Scales x w b.toLinearMap)
    {n : ℕ} (L : Jets I R n →ₗ[ℂ] Jets I R n) (a : R)
    (hL : ∀ r, L (jet I n r) = jet I n (b r * a)) :
    LinearMap.trace ℂ _ L = ε a * jetTraces hx hb n := by
  have hn : IsNilpotent (L - ε a • jetOperator hx hb n) := by
    apply jet_nilpotent_of_raises
    intro k r hr
    have ha : a - algebraMap ℂ R (ε a) ∈ I := by
      rw [← hI, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
    have hpow : I ^ k • (⊤ : Submodule R R) = I ^ k := Ideal.mul_top _
    have hr' : b r ∈ I ^ k := by
      rw [← hpow]
      exact invariant_powers hx hb (P := ⊤) (fun _ _ => Submodule.mem_top) k r (show r ∈ I ^ k • (⊤ : Submodule R R) by rw [hpow]; exact hr)
    refine ⟨b r * (a - algebraMap ℂ R (ε a)), ?_, ?_⟩
    · rw [pow_succ]
      exact Ideal.mul_mem_mul hr' ha
    rw [LinearMap.sub_apply, LinearMap.smul_apply, hL, jetOperator_jet,
      ← map_smul, ← map_sub, mul_sub, mul_comm (b r) (algebraMap ℂ R (ε a)), Algebra.smul_def (ε a) (b.toLinearMap r)]
    rfl
  have ht := (LinearMap.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rw [map_sub, map_smul, sub_eq_zero] at ht
  exact ht

variable {M : Type*} [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
variable {T : M →ₗ[ℂ] M}

/-- In any finite basis of a free module with a semilinear action, the
trace on each jet equals the base jet trace times the sum of the diagonal
entries evaluated at the point. The basis vectors need not be eigenvectors. -/
theorem jetTraces_basis [IsNoetherianRing R] [Module.Finite R M]
    (ε : R →ₐ[ℂ] ℂ) (hI : RingHom.ker ε = I)
    (hx : Ideal.span (Set.range x) = I) (hb : Scales x w b.toLinearMap)
    (hT : Scales x w T) (ht : ∀ r y, T (r • y) = b r • T y)
    {κ : Type*} [Fintype κ] (B : Module.Basis κ R M) (n : ℕ) :
    jetTraces hx hT n = (∑ i, ε (B.repr (T (B i)) i)) * jetTraces hx hb n := by
  let j := fun i => jetMap I n (LinearMap.toSpanSingleton R M (B i))
  let p := fun i => jetMap I n (B.coord i)
  let t := jetOperator hx hT n
  have h : t = ∑ i, (t.comp (j i)).comp (p i) := by
    apply LinearMap.ext
    intro v
    obtain ⟨y, rfl⟩ := jet_surjective I n v
    rw [LinearMap.sum_apply]
    simp only [j, p, LinearMap.comp_apply, jetMap_jet, LinearMap.toSpanSingleton_apply,
      Module.Basis.coord_apply, ← map_sum, B.sum_repr]
  let : Module.Finite ℂ (Jets I M n) := finiteJets_of_point ε hI n
  let : Module.Finite ℂ (Jets I R n) := finiteJets_of_point ε hI n
  change LinearMap.trace ℂ _ t = _
  rw [h, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.trace_comp_comm' (p i) (t.comp (j i))]
  apply trace_baseJet_mul ε hI hx hb
  intro r
  simp only [p, t, j, LinearMap.comp_apply, jetMap_jet, LinearMap.toSpanSingleton_apply,
    jetOperator_jet, ht, map_smul, smul_eq_mul, Module.Basis.coord_apply]

/-- For a finite free term over a Noetherian complex algebra, an
equivariant scalar extension to the point computes the coefficient of
the base jet trace at every order. This is the formula needed for each
term of the local ordered resolution. -/
theorem jetTraces_free [IsNoetherianRing R] [Module.Finite R M] [Module.Free R M]
    (ε : R →ₐ[ℂ] ℂ) (hI : RingHom.ker ε = I)
    (hx : Ideal.span (Set.range x) = I) (hb : Scales x w b.toLinearMap)
    (hT : Scales x w T) (ht : ∀ r y, T (r • y) = b r • T y)
    [Algebra R ℂ] (hr : algebraMap R ℂ = ε.toRingHom)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower R ℂ V]
    (U : V →ₗ[ℂ] V) (sp : M →ₗ[R] V) (hbase : IsBaseChange ℂ sp)
    (he : ∀ y, sp (T y) = U (sp y)) (n : ℕ) :
    jetTraces hx hT n = LinearMap.trace ℂ V U * jetTraces hx hb n := by
  classical
  let B := Module.Free.chooseBasis R M
  rw [jetTraces_basis ε hI hx hb hT ht B, LinearMap.trace_eq_matrix_trace ℂ (hbase.basis B), Matrix.trace]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hbase.basis_apply, ← he, hbase.basis_repr_comp_apply]
  exact (DFunLike.congr_fun hr _).symm

end
end UnionCorr.FilteredTrace
