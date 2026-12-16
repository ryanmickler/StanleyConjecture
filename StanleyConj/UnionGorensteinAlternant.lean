import StanleyConj.UnionFamilyRecovery
import StanleyConj.UnionRelativeKernel
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# The alternating multiplication pairing and its field fibres

We use the chart determinant of `UnionFibreAlternant`, which expresses
Haiman's alternating projection in the monomial basis (Mark Haiman,
*Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*,
arXiv:math/0010246v2, Proposition 3.7.2, (38)–(39), p. 17).
The determinant descends to the ordered algebra, changes by the sign
and commutes with base change. For a finite projective algebra,
perfectness on the chart implies perfectness on every field fibre.
-/

open MvPolynomial
namespace UnionCorr.Isospectral
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The sign of a permutation viewed as a unit of the coefficient ring. -/
def orderedSign (R : Type) [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Equiv.Perm ι) : Rˣ :=
  Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign g)

/-- The restriction of the sign to the two blocks is the product of the signs. -/
theorem orderedSign_sumCongr {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (g : Equiv.Perm ι) (h : Equiv.Perm κ) :
    orderedSign R (g.sumCongr h) = orderedSign R g * orderedSign R h := by
  unfold orderedSign
  rw [Equiv.Perm.sign_sumCongr, map_mul]

section Alternant
variable {μ : YoungDiagram} {R : Type} [CommRing R] [Algebra ℂ R] [IsReduced R]
  (p : ChartRing μ →ₐ[ℂ] R) (h0 : (0, 0) ∈ μ.cells)
local notation "P" => MvPolynomial (Cell μ × Fin 2) R
local notation "A" => (P ⧸ orderedSpectrumFibreIdeal μ (Cell μ) p)

/-- The determinant coefficient on the ordered algebra over a reduced
base. Descent uses vanishing on the ideal extended from the total cover,
including when the ordered algebra itself has nilpotents. -/
def orderedAlternant : Module.Dual R A :=
  ((orderedSpectrumFibreIdeal μ (Cell μ) p).restrictScalars R).liftQ
    (orderedAlternatingCoefficient (chartHomEquiv μ p).2 h0) (by
      have hp : (⊥ : Ideal (ChartRing μ)).radical ≤ RingHom.ker p.toRingHom := by
        rintro a ⟨n, hn⟩
        exact ((show IsNilpotent a from ⟨n, Ideal.mem_bot.mp hn⟩).map p).eq_zero
      exact fun f hf => orderedAlternatingCoefficient_vanishes_on_family p hp h0 f hf)

/-- Multiplication followed by the determinant coefficient, viewed as a
map from the ordered algebra to its linear dual over the base. -/
def orderedAlternantPairing : A →ₗ[R] Module.Dual R A where
  toFun x := (orderedAlternant p h0).comp (LinearMap.mulLeft R x)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change orderedAlternant p h0 ((x + y) * z) =
      orderedAlternant p h0 (x * z) + orderedAlternant p h0 (y * z)
    rw [add_mul, map_add]
  map_smul' r x := by
    apply LinearMap.ext
    intro z
    change orderedAlternant p h0 ((r • x) * z) = r • orderedAlternant p h0 (x * z)
    rw [smul_mul_assoc, map_smul]

omit [IsReduced R] in
/-- On monic monomials the rows in the determinant are the chart
coordinates of the individual label factors. -/
private theorem alternant_monomial (d : Cell μ × Fin 2 →₀ ℕ) :
    orderedAlternatingCoefficient (chartHomEquiv μ p).2 h0 (monomial d 1) =
      (Matrix.of fun i : Cell μ => ChartBasis.phi (chartHomEquiv μ p).2 h0
        (monomial (Finsupp.equivFunOnFinite.symm (fun j => d (i,j))) 1)).det :=
  Module.Basis.constr_basis _ _ _ _

/-- Relabelling the ordered coordinates permutes the rows of the chart
determinant, so the alternating functional transforms by the sign. -/
theorem orderedAlternant_relabel (g : Equiv.Perm (Cell μ)) (x : A) :
    orderedAlternant p h0 (orderedSpectrumFibreRelabel g p x) =
      (orderedSign R g : R) * orderedAlternant p h0 x := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [orderedSpectrumFibreRelabel_mk]
  let a := orderedAlternatingCoefficient (chartHomEquiv μ p).2 h0
  change a (rename (Prod.map g id) f) = _ * a f
  induction f using MvPolynomial.induction_on' with
  | add f f' hf hf' => rw [map_add, map_add, map_add, hf, hf', mul_add]
  | monomial d r =>
    have he : a (rename (Prod.map g id) (monomial d 1)) = (orderedSign R g : R) * a (monomial d 1) := by
      let u := Prod.map g (id : Fin 2 → Fin 2)
      have hu : Function.Injective u := g.injective.prodMap Function.injective_id
      let m (b : Cell μ × Fin 2 →₀ ℕ) := Matrix.of fun i : Cell μ =>
        ChartBasis.phi (chartHomEquiv μ p).2 h0
          (monomial (Finsupp.equivFunOnFinite.symm (fun j => b (i,j))) 1)
      have hm : m (d.mapDomain u) = (m d).submatrix g.symm id := by
        ext i k
        have hv : (fun j : Fin 2 => d.mapDomain u (i,j)) = (fun j => d (g.symm i,j)) := by
          funext j
          simpa [u] using Finsupp.mapDomain_apply hu d (g.symm i,j)
        simp only [m, Matrix.of_apply, Matrix.submatrix_apply, id_eq, hv]
      unfold a
      rw [rename_monomial, alternant_monomial, alternant_monomial]
      change (m (d.mapDomain u)).det = _ * (m d).det
      rw [hm, Matrix.det_permute, Equiv.Perm.sign_symm]
      rfl
    have hr : monomial d r = r • (monomial d 1 : P) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul, map_smul, he, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The determinant functional respects coefficient extension between
reduced bases. Both ordered ideals are specialized from the same chart. -/
theorem orderedAlternant_specialize {K : Type} [Field K] [Algebra ℂ K]
    [Algebra R K] [IsScalarTower ℂ R K] (x : A) :
    let g := IsScalarTower.toAlgHom ℂ R K
    orderedAlternant (g.comp p) h0
        (polynomialQuotientSpecialize (map_orderedSpectrumFibreIdeal p g) x) =
      algebraMap R K (orderedAlternant p h0 x) := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (map_orderedAlternatingCoefficient (algebraMap R K) (chartHomEquiv μ p).2 h0 f).symm

end Alternant

/-- If the source of a base change to a field is finite projective, a
surjective pairing remains perfect on that field fibre. A splitting
through a finite free module expresses each fibre functional as a
linear combination of specializations of functionals on the source. -/
theorem perfect_on_field_of_projective {R K M N : Type} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module K N] [IsScalarTower R K N] [FiniteDimensional K N]
    {j : M →ₗ[R] N} (hj : IsBaseChange K j)
    (B : M →ₗ[R] Module.Dual R M) (C : N →ₗ[K] Module.Dual K N)
    (hB : Function.Surjective B)
    (h : ∀ x y, C (j x) (j y) = algebraMap R K (B x y)) :
    Function.Bijective C := by
  obtain ⟨n,f,g,_,_,hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let b := Pi.basisFun R (Fin n)
  choose t ht using fun i => hB ((b.coord i).comp g)
  have hs : Function.Surjective C := by
    intro l
    refine ⟨∑ i, l (j (f (b i))) • j (t i), ?_⟩
    apply hj.algHom_ext
    intro y
    have he : (∑ i, b.repr (g y) i • f (b i)) = y := by
      simp only [← map_smul, ← map_sum, b.sum_repr]
      exact LinearMap.congr_fun hfg y
    conv_rhs => rw [← he]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smul, LinearMap.smul_apply, h, ht,
      LinearMap.comp_apply, Module.Basis.coord_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
    simp [Algebra.smul_def]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (@Subspace.dual_finrank_eq K N _ _ _).symm).mpr hs,hs⟩

end
end UnionCorr.Isospectral
