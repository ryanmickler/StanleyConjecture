import StanleyConj.DolegaExact
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Ideal.Colon

/-!
# From local contractions to powers of the shifts

In §4 of `notes/macdonald_cumulants/schur_positivity.md` the complex is contractible after
localization at every prime that omits some shift. This file deduces that a power of each shift
kills each cohomology class, which is the hypothesis of `StanleyConj.DolegaExact`. It clears
denominators for one cocycle at a time, so no common denominator for the contraction is needed. The
argument with the radical of the annihilator is the one in the proof of Theorem 7.1 of *Schur
positivity of LLT and Macdonald cumulants*, Hexagon 2612.09825v1, contributed by A. Hu, p. 11,
https://hexagonmath.org/pdf/2612.09825v1#page=11.
-/

namespace Dolega.Exact

noncomputable section

variable {R : Type*} [CommRing R] {M : ℕ → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  (δ : ∀ i, M i →ₗ[R] M (i + 1))

/-- A contracting homotopy through degree `n`, including the identity
in degree zero where the incoming differential vanishes. -/
def ContractsThrough (n : ℕ) : Prop :=
  ∃ h : ∀ i, M (i + 1) →ₗ[R] M i, (∀ z, h 0 (δ 0 z) = z) ∧
    ∀ i < n, ∀ z, δ i (h i z) + h (i + 1) (δ (i + 1) z) = z

/-- Applying the contraction to a cocycle gives a primitive in positive
degrees and shows that the cocycle itself is zero in degree zero. -/
theorem ker_le_boundaries_of_contraction {n i : ℕ} (hc : ContractsThrough δ n) (hi : i ≤ n) :
    LinearMap.ker (δ i) ≤ boundaries δ i := by
  obtain ⟨h, h0, hs⟩ := hc
  intro z hz
  rw [LinearMap.mem_ker] at hz
  cases i with
  | zero =>
    rw [boundaries, Submodule.mem_bot, ← h0 z, hz, map_zero]
  | succ i =>
    refine ⟨h i z, ?_⟩
    simpa only [hz, map_zero, add_zero] using hs i hi z

/-- The termwise differential after localization at `S`. -/
def localize (S : Submonoid R) (i : ℕ) :
    LocalizedModule S (M i) →ₗ[Localization S] LocalizedModule S (M (i + 1)) :=
  LocalizedModule.map S (δ i)

/-- Clearing both the primitive's denominator and the equality in the
localized module makes a multiple of the original vector a coboundary. -/
theorem exists_smul_mem_boundaries (S : Submonoid R) (i : ℕ) (z : M i)
    (hz : LocalizedModule.mk z 1 ∈ boundaries (M := fun j => LocalizedModule S (M j))
      (localize δ S) i) : ∃ a ∈ S, a • z ∈ boundaries δ i := by
  cases i with
  | zero =>
    rw [boundaries, Submodule.mem_bot] at hz
    simpa only [boundaries, Submodule.mem_bot] using
      (LocalizedModule.mem_ker_mkLinearMap_iff (S := S) (m := z)).mp hz
  | succ i =>
    obtain ⟨w, hw⟩ := hz
    induction w using LocalizedModule.induction_on with
    | _ v s =>
      rw [localize, LocalizedModule.map_mk, LocalizedModule.mk_eq] at hw
      obtain ⟨u, hu⟩ := hw
      rw [one_smul] at hu
      refine ⟨↑(u * s), (u * s).property, (u : R) • v, ?_⟩
      rw [map_smul, Submonoid.coe_mul, mul_smul]
      exact hu

/-- Local vanishing of the class of a cocycle at every prime avoiding
`x` puts `x` in the radical of the annihilator of that class. -/
theorem powerTorsion_of_local_exact (i : ℕ) (x : R)
    (he : ∀ (p : Ideal R) [p.IsPrime], x ∉ p →
      LinearMap.ker (localize δ p.primeCompl i) ≤
        boundaries (M := fun j => LocalizedModule p.primeCompl (M j))
          (localize δ p.primeCompl) i) :
    PowerTorsion δ i x := by
  intro z hz
  have hx : x ∈ ((boundaries δ i).colon {z}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hp, hprime⟩
    by_contra hxp
    obtain ⟨a, ha, haz⟩ := exists_smul_mem_boundaries δ p.primeCompl i z
      (he p hxp (by rw [LinearMap.mem_ker, localize, LocalizedModule.map_mk, hz,
        LocalizedModule.zero_mk]))
    exact ha (hp (Submodule.mem_colon_singleton.mpr haz))
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  exact ⟨n, Submodule.mem_colon_singleton.mp hn⟩

/-- A contraction through `n` at every prime avoiding `x` gives power
annihilation in every degree through `n`, including the last one. -/
theorem powerTorsion_of_local_contractions {n : ℕ} (x : R)
    (hc : ∀ (p : Ideal R) [p.IsPrime], x ∉ p →
      ContractsThrough (M := fun j => LocalizedModule p.primeCompl (M j))
        (localize δ p.primeCompl) n) (i : ℕ) (hi : i ≤ n) :
    PowerTorsion δ i x :=
  powerTorsion_of_local_exact δ i x fun p _ hp =>
    ker_le_boundaries_of_contraction _ (hc p hp) hi

open MvPolynomial

variable {K σ : Type*} [CommRing K] [Fintype σ]
  {C : ℕ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module (MvPolynomial σ K) (C i)]
  (d : ∀ i, C i →ₗ[MvPolynomial σ K] C (i + 1))

/-- The local statement of §4. At every prime that omits some shift, the localized complex has a
contraction through its last degree. -/
def ContractsOffOrigin : Prop :=
  ∀ (p : Ideal (MvPolynomial σ K)) [p.IsPrime], (∃ j, X j ∉ p) →
    ContractsThrough (M := fun i => LocalizedModule p.primeCompl (C i))
      (localize d p.primeCompl) (Fintype.card σ)

/-- If the complex contracts away from the origin, a power of each variable kills each cohomology
class, also in the last degree. -/
theorem powerTorsion_of_contractsOffOrigin (hc : ContractsOffOrigin d)
    (i : ℕ) (hi : i ≤ Fintype.card σ) (j : σ) : PowerTorsion d i (X j) :=
  powerTorsion_of_local_contractions d (X j) (fun p _ hp => hc p ⟨j, hp⟩) i hi

/-- The contractions of §4 and the flatness of the terms imply the exactness of §5. The terms need
not be finite. -/
theorem exact_of_contractsOffOrigin (hd : IsComplex d)
    (hf : ∀ i ≤ Fintype.card σ, Module.Flat (MvPolynomial σ K) (C i))
    (hc : ContractsOffOrigin d) :
    ∀ i < Fintype.card σ, LinearMap.ker (d i) = boundaries d i :=
  exact_of_variable_powers d hd hf fun i hi => powerTorsion_of_contractsOffOrigin d hc i hi.le

end
end Dolega.Exact
