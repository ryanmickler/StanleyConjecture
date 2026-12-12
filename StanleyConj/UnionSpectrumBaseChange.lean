import StanleyConj.UnionIsospectralChart
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Base change of the ordered-spectrum equations

The coefficients of a multiplication characteristic polynomial are polynomial
functions of the coefficients of the test polynomial. Interpolation over an
infinite ground field therefore lets us test the spectrum after arbitrary
extension of scalars, even when the target has nilpotents.
-/

open MvPolynomial

namespace UnionCorr.Isospectral
noncomputable section

variable {K R S : Type*} [Field K] [Infinite K] [CommRing R] [CommRing S]
variable [Algebra K R] [Algebra K S]

/-- A polynomial with coefficients in a ground-field algebra is zero if it
vanishes at every tuple of ground-field scalars. The coefficient algebra may
have nilpotents. Applying each linear functional on the coefficient algebra
reduces the assertion to polynomial extensionality over the infinite field. -/
private theorem eq_zero_of_eval_scalars {σ : Type*} (p : MvPolynomial σ R)
    (h : ∀ x : σ → K, eval (algebraMap K R ∘ x) p = 0) : p = 0 := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [coeff_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro l
  let q : MvPolynomial σ K := AddMonoidAlgebra.map l.toAddMonoidHom p
  have he (x : σ → K) : eval x q = l (eval (algebraMap K R ∘ x) p) := by
    change eval x (AddMonoidAlgebra.map l.toAddMonoidHom p) = _
    clear h q
    induction p using MvPolynomial.induction_on' with
    | add f g hf hg => rw [AddMonoidAlgebra.map_add, map_add, map_add, map_add, hf, hg]
    | monomial m r =>
      rw [show AddMonoidAlgebra.map l.toAddMonoidHom (monomial m r) = monomial m (l r) from
        AddMonoidAlgebra.map_single .., eval_monomial, eval_monomial]
      have hp : m.prod (fun i n => (algebraMap K R ∘ x) i ^ n) =
          algebraMap K R (m.prod fun i n => x i ^ n) := by
        simp [Finsupp.prod]
      rw [hp, mul_comm r, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hq : q = 0 := MvPolynomial.funext (fun x => by rw [he, h, map_zero, map_zero])
  simpa only [q, coeff_addMonoidAlgebraMap, LinearMap.toAddMonoidHom_coe, coeff_zero] using
    congrArg (coeff d) hq

variable {μ : YoungDiagram} {v : ChartVar μ → R} {ι : Type*} [Fintype ι]

/-- To prescribe an ordered spectrum on a chart over an algebra of an infinite
field, it suffices to test plane polynomials with coefficients in that field.
Formal coefficients interpolate a polynomial with arbitrary coefficients in the
base algebra. In particular the assertion holds on infinitesimal families. -/
theorem charpoly_eq_of_ground_tests (hv : IsChartPoint μ v) (P : ι → Fin 2 → R)
    (h : ∀ f : MvPolynomial (Fin 2) K,
      (ChartBasis.ev hv (MvPolynomial.map (algebraMap K R) f)).charpoly =
        orderedPolynomial P (MvPolynomial.map (algebraMap K R) f))
    (f : MvPolynomial (Fin 2) R) : (ChartBasis.ev hv f).charpoly = orderedPolynomial P f := by
  classical
  let D := Fin 2 →₀ ℕ
  let T := MvPolynomial D R
  let g : MvPolynomial (Fin 2) T := ∑ d ∈ f.support, monomial d (X d)
  let z := hv.map (C : R →+* T)
  let Q (i : ι) := (C : R →+* T) ∘ P i
  let diff := (ChartBasis.ev z g).charpoly - orderedPolynomial Q g
  have spec (x : D → R) : diff.map (eval x) =
      (ChartBasis.ev hv (MvPolynomial.map (eval x) g)).charpoly -
        orderedPolynomial P (MvPolynomial.map (eval x) g) := by
    change ((ChartBasis.ev z g).charpoly - orderedPolynomial Q g).map (eval x) = _
    rw [Polynomial.map_sub]
    have hM := (ChartBasis.charpoly_map_ev z (eval x) g).symm
    have hQ := map_orderedPolynomial (eval x) Q g
    simp only [Function.comp_def, Q, eval_C] at hQ
    have hz : (eval x) ∘ (C : R →+* T) ∘ v = v := by funext i; exact eval_C ..
    simp only [hz] at hM
    exact congrArg₂ (fun a b : Polynomial R => a - b) hM hQ
  have hg (x : D → R) :
      MvPolynomial.map (eval x) g = ∑ d ∈ f.support, monomial d (x d) := by
    simp [g, map_monomial]
  have hd : diff = 0 := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    apply eq_zero_of_eval_scalars (K := K)
    intro x
    rw [← Polynomial.coeff_map, spec, hg]
    let f₀ : MvPolynomial (Fin 2) K := ∑ d ∈ f.support, monomial d (x d)
    have hx : MvPolynomial.map (algebraMap K R) f₀ =
        ∑ d ∈ f.support, monomial d ((algebraMap K R ∘ x) d) := by simp [f₀, map_monomial]
    rw [← hx, h, sub_self, Polynomial.coeff_zero]
  have e := spec (fun d => coeff d f)
  rw [hd, Polynomial.map_zero, hg, support_sum_monomial_coeff] at e
  exact sub_eq_zero.mp e.symm

/-- Under any ground-field algebra map the ordered-spectrum equations vanish
exactly when the target family has the prescribed spectrum. Both algebras
can be nonreduced. This is the factorization criterion for maps out of a
spectrum chart. -/
theorem spectrumIdeal_le_ker_iff_baseChange (q : R →ₐ[K] S) (hv : IsChartPoint μ v)
    (P : ι → Fin 2 → R) :
    spectrumIdeal v hv P ≤ RingHom.ker q.toRingHom ↔
      HasOrderedSpectrum (pointIdeal μ (q.toRingHom ∘ v)) (fun i => q.toRingHom ∘ P i) := by
  rw [hasOrderedSpectrum_pointIdeal_iff (hv.map q.toRingHom)]
  refine ⟨fun h => charpoly_eq_of_ground_tests (K := K) _ _ (fun f => ?_),
    spectrumIdeal_le_ker_of_charpoly q.toRingHom hv P⟩
  let g := MvPolynomial.map (algebraMap K R) f
  have hg : MvPolynomial.map q.toRingHom g = MvPolynomial.map (algebraMap K S) f := by
    simp only [g, map_map]
    rw [show q.toRingHom.comp (algebraMap K R) = algebraMap K S from RingHom.ext q.commutes]
  rw [← hg, ChartBasis.charpoly_map_ev, ← map_orderedPolynomial]
  apply Polynomial.ext
  intro n
  have hm := h (Ideal.subset_span (show ((ChartBasis.ev hv g).charpoly - orderedPolynomial P g).coeff n ∈
    Set.range _ from ⟨(g, n), rfl⟩))
  simpa only [RingHom.mem_ker, Polynomial.coeff_sub, map_sub, sub_eq_zero, Polynomial.coeff_map] using hm

/-- Extending scalars along an algebra map over an infinite field sends the
spectrum ideal to the spectrum ideal of the extended chart. The equality is
scheme-theoretic and requires neither flatness nor reducedness. In particular
it applies to imposing a collision of specified support sections. -/
theorem map_spectrumIdeal_of_algHom (q : R →ₐ[K] S) (hv : IsChartPoint μ v)
    (P : ι → Fin 2 → R) :
    (spectrumIdeal v hv P).map q.toRingHom =
      spectrumIdeal (q.toRingHom ∘ v) (hv.map q.toRingHom) (fun i => q.toRingHom ∘ P i) := by
  let I := (spectrumIdeal v hv P).map q.toRingHom
  let J := spectrumIdeal _ (hv.map q.toRingHom) (fun i => q.toRingHom ∘ P i)
  have test {T : Type _} [CommRing T] [Algebra K T] (f : S →ₐ[K] T) :
      I ≤ RingHom.ker f.toRingHom ↔ J ≤ RingHom.ker f.toRingHom := by
    rw [show I = _ from rfl, Ideal.map_le_iff_le_comap]
    change spectrumIdeal v hv P ≤ RingHom.ker (f.comp q).toRingHom ↔ _
    exact (spectrumIdeal_le_ker_iff_baseChange (f.comp q) hv P).trans
      (spectrumIdeal_le_ker_iff_baseChange f (hv.map q.toRingHom) (fun i => q.toRingHom ∘ P i)).symm
  have hI := test (Ideal.Quotient.mkₐ K I)
  have hJ := test (Ideal.Quotient.mkₐ K J)
  simp only [Ideal.Quotient.mkₐ_toRingHom, Ideal.mk_ker] at hI hJ
  exact le_antisymm (hJ.mpr le_rfl) (hI.mp le_rfl)

end
end UnionCorr.Isospectral
