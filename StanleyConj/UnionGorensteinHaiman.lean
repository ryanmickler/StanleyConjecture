import StanleyConj.UnionGorensteinAlternant
import StanleyConj.UnionProcesiFreeOpen
import StanleyConj.UnionGorensteinFibre

/-!
# Multiplication pairings on the two ordered residue algebras

Haiman's pairing on a single chart is the published input. We prove
perfectness on each fibre, the identities for multiplication and
permutation of the labels, and compatibility with the two input blocks.
-/

open MvPolynomial
open scoped TensorProduct
namespace UnionCorr.Isospectral
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 6

variable {K : Type} [Field K]

section Single

/-- **Cited theorem.** On one reduced monomial-basis chart of positive
colength, the ordered algebra maps isomorphically to its dual by
multiplication followed by the determinant coefficient.

**Source.** Mark Haiman, *Hilbert schemes, polygraphs, and the Macdonald
positivity conjecture*, J. Amer. Math. Soc. 14 (2001), 941–1006,
arXiv:math/0010246v2, Proposition 3.7.2, (38)–(39), p. 17, Proposition
3.7.3, pp. 17–18, proof of Proposition 3.7.4, (44)–(45), and Theorem 1,
p. 19. https://arxiv.org/pdf/math/0010246v2#page=19

**Translation.** The map (45) sends a section of `P = ρ_* 𝒪_X` to
multiplication followed by alternation, with values in the top exterior
power of the tautological bundle. Haiman proves it is an isomorphism.
The `n!` hypothesis of Proposition 3.7.4 follows from Theorem 1 and
Proposition 3.7.3. We state (45) on the reduced Hilbert chart in its
monomial basis. The monomial-basis chart represents the Hilbert functor
on its basis open by `chartFamilyEquiv`. The ordered algebra is the
coordinate ring over the chart of the reduced Hilbert–Chow fibre product
of Definition 3.2.4 (p. 9), as in `comap_chartChowFibreIdeal_radical`,
so it is Haiman's `P` on the chart. The basis trivializes the
determinant line and indexes the labels. Haiman's (20)–(21), p. 11,
identify the alternation operator with the exterior product. In these
coordinates the map (38) is therefore the determinant coefficient
`orderedAlternatingCoefficient`, with no further scalar; see
`orderedAlternatingCoefficient_prod`. The quotient map on the base
restricts to the reduced chart.

**Check.** On 16 December 2026 we checked the map (38), its kernel in
(39), Proposition 3.7.3, the rank argument and the module identity
following (45), and Theorem 1 in the v2 PDF. This admission is only
bijectivity of the concrete chart map. Descent of the determinant,
specialization to fields, the multiplication and sign identities,
relabelling and the two-block calculation are proved in Lean. -/
theorem haiman2001_prop_3_7_4_orderedChart_pairing (μ : YoungDiagram)
    (h0 : (0, 0) ∈ μ.cells) :
    Function.Bijective (orderedAlternantPairing (R := ReducedChartRing μ)
      (Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (ChartRing μ)).radical) h0) := by
  sorry

variable [Algebra ℂ K]

/-- Over a reduced Noetherian base, flatness makes the finite ordered
algebra projective. The specialized determinant is therefore perfect
whenever the determinant pairing on the base is perfect. -/
theorem orderedAlternantPairing_baseChange {μ : YoungDiagram} {R : Type} [CommRing R]
    [Algebra ℂ R] [IsReduced R] [IsNoetherianRing R]
    (u : ChartRing μ →ₐ[ℂ] R) (v : R →ₐ[ℂ] K) (h0 : (0, 0) ∈ μ.cells)
    (hb : Function.Bijective (orderedAlternantPairing u h0)) :
    Function.Bijective (orderedAlternantPairing (v.comp u) h0) := by
  let : Algebra R K := v.toRingHom.toAlgebra
  let : IsScalarTower ℂ R K := IsScalarTower.of_algebraMap_eq' v.comp_algebraMap.symm
  let A := MvPolynomial (Cell μ × Fin 2) R ⧸ orderedSpectrumFibreIdeal μ (Cell μ) u
  let : Nonempty (Cell μ) := ⟨⟨_,h0⟩⟩
  let : Module.Finite R A := orderedSpectrumFibre_finite (ι := Cell μ) u
  let : Module.Flat R A := orderedSpectrumFibre_flat (ι := Cell μ) u (by simp [Cell, YoungDiagram.size])
  let := Module.finitePresentation_of_finite R A
  let : Module.Projective R A := Module.Flat.projective_of_finitePresentation
  let := orderedSpectrumFibre_finite (ι := Cell μ) (v.comp u)
  let hj := isBaseChange_polynomialQuotientSpecialize
    (R := R) (S := K) (map_orderedSpectrumFibreIdeal (ι := Cell μ) u v)
  refine perfect_on_field_of_projective hj (orderedAlternantPairing u h0)
    (orderedAlternantPairing (v.comp u) h0) hb.surjective ?_
  intro x y
  let j := polynomialQuotientSpecialize (R := R) (S := K)
    (map_orderedSpectrumFibreIdeal (ι := Cell μ) u v)
  change orderedAlternant (v.comp u) h0 (j x * j y) = algebraMap R K (orderedAlternant u h0 (x * y))
  rw [← map_mul j]
  exact orderedAlternant_specialize (K := K) u h0 (x * y)

/-- At a field-valued point of a nonempty chart, the scheme-theoretic
fibre has the perfect determinant pairing obtained by base change from
Haiman's chart map (45). The point factors through the reduced chart. -/
theorem orderedAlternantPairing_bijective {μ : YoungDiagram} (p : ChartRing μ →ₐ[ℂ] K)
    (h0 : (0, 0) ∈ μ.cells) : Function.Bijective (orderedAlternantPairing p h0) := by
  have hp : ∀ a ∈ (⊥ : Ideal (ChartRing μ)).radical, p a = 0 := by
    rintro a ⟨n, hn⟩
    exact ((show IsNilpotent a from ⟨n, Ideal.mem_bot.mp hn⟩).map p).eq_zero
  let : IsNoetherianRing (ChartRing μ) := Algebra.FiniteType.isNoetherianRing ℂ _
  let : IsNoetherianRing (ReducedChartRing μ) := inferInstance
  let I := (⊥ : Ideal (ChartRing μ)).radical
  have h := orderedAlternantPairing_baseChange (R := ReducedChartRing μ) (μ := μ)
    (Ideal.Quotient.mkₐ ℂ I) (Ideal.Quotient.liftₐ I p hp) h0
    (haiman2001_prop_3_7_4_orderedChart_pairing μ h0)
  rw [Ideal.Quotient.liftₐ_comp] at h
  exact h

/-- An arbitrary labelling of one nonempty ordered fibre admits a
perfect pairing self-adjoint for multiplication and equivariant up to
the sign. Conjugation by the chosen bijection preserves that sign. -/
theorem orderedFibre_pairing {μ : YoungDiagram}
    (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (hι : Fintype.card ι = μ.size)
    (p : ChartRing μ →ₐ[ℂ] K) :
    let P := MvPolynomial (ι × Fin 2) K ⧸ orderedSpectrumFibreIdeal μ ι p
    ∃ B : P ≃ₗ[K] Module.Dual K P, (∀ a x y, B (a * x) y = B x (a * y)) ∧
      ∀ (g : Equiv.Perm ι) x y, B (orderedSpectrumFibreRelabel g p x)
        (orderedSpectrumFibreRelabel g p y) = (orderedSign K g : K) * B x y := by
  let e : ι ≃ Cell μ := Fintype.equivOfCardEq (hι.trans (by simp [Cell, YoungDiagram.size]))
  let i := e (Classical.arbitrary ι)
  have h0 := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) i.2
  let b := LinearEquiv.ofBijective _ (orderedAlternantPairing_bijective p h0)
  let t := orderedSpectrumFibreRelabel e p
  refine ⟨t.toLinearEquiv.trans (b.trans t.toLinearEquiv.dualMap), ?_, ?_⟩
  · intro a x y
    change orderedAlternant p h0 (t (a * x) * t y) = orderedAlternant p h0 (t x * t (a * y))
    rw [map_mul t, map_mul t, mul_assoc, mul_left_comm]
  · intro g x y
    have ht (w) : t (orderedSpectrumFibreRelabel g p w) =
        orderedSpectrumFibreRelabel (e.permCongr g) p (t w) := by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective w
      simp only [t, orderedSpectrumFibreRelabel_mk, rename_rename]
      apply congrArg (Ideal.Quotient.mk _)
      have he : (Prod.map e (id : Fin 2 → Fin 2)) ∘ Prod.map g id =
          Prod.map (e.permCongr g) id ∘ Prod.map e id := by
        funext z
        simp [Prod.map]
      rw [he]
    change orderedAlternant p h0
      (t (orderedSpectrumFibreRelabel g p x) * t (orderedSpectrumFibreRelabel g p y)) =
        (orderedSign K g : K) * orderedAlternant p h0 (t x * t y)
    rw [ht, ht, ← map_mul, orderedAlternant_relabel, orderedSign, Equiv.Perm.sign_permCongr]
    rfl

end Single

section Tensor
variable {M N : Type} [CommRing M] [CommRing N] [Algebra K M] [Algebra K N]
  [FiniteDimensional K M] (B : M ≃ₗ[K] Module.Dual K M) (C : N ≃ₗ[K] Module.Dual K N)

/-- The product pairing is perfect by the finite Hom-tensor identity. -/
def tensorMultiplicationPairing :
    (M ⊗[K] N) ≃ₗ[K] Module.Dual K (M ⊗[K] N) :=
  (TensorProduct.congr B C).trans ((dualTensorHomEquiv K M (Module.Dual K N)).trans
    (TensorProduct.lift.equiv (.id K) M N K))

/-- The pairing of two pure tensors is the product of the separate pairings. -/
theorem tensorMultiplicationPairing_tmul (x x' : M) (y y' : N) :
    tensorMultiplicationPairing B C (x ⊗ₜ[K] y) (x' ⊗ₜ[K] y') = B x x' * C y y' := rfl

/-- Multiplication by any element of the tensor product is self-adjoint
when this holds in each factor. -/
theorem tensorMultiplicationPairing_mul
    (hB : ∀ a x y, B (a * x) y = B x (a * y))
    (hC : ∀ a x y, C (a * x) y = C x (a * y))
    (a x y : M ⊗[K] N) :
    tensorMultiplicationPairing B C (a * x) y = tensorMultiplicationPairing B C x (a * y) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h h' => simp only [add_mul, map_add, LinearMap.add_apply, h, h']
  | tmul a b =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add _ _ h h' => simp only [mul_add, map_add, LinearMap.add_apply, h, h']
    | tmul x u =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add _ _ h h' => simp only [mul_add, map_add, h, h']
      | tmul y v =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          tensorMultiplicationPairing_tmul, tensorMultiplicationPairing_tmul, hB, hC]

/-- The tensor product of algebra automorphisms acts on the product
pairing by the product character. -/
theorem tensorMultiplicationPairing_congr (u : M ≃ₐ[K] M) (v : N ≃ₐ[K] N)
    (r s : K) (hu : ∀ x y, B (u x) (u y) = r * B x y)
    (hv : ∀ x y, C (v x) (v y) = s * C x y)
    (x y : M ⊗[K] N) :
    tensorMultiplicationPairing B C (Algebra.TensorProduct.congr u v x)
      (Algebra.TensorProduct.congr u v y) = r * s * tensorMultiplicationPairing B C x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, mul_add, h, h']
  | tmul x a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add _ _ h h' => simp only [map_add, mul_add, h, h']
    | tmul y b =>
      simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
        AlgEquiv.coe_toAlgHom, tensorMultiplicationPairing_tmul, hu, hv]
      ring

end Tensor

variable [Algebra ℂ K]

/-- Three applications of the single-fibre pairing supply the two
pairings used by the ordered resolution. The quotient equivalence sends
the two-block action to the tensor product action. -/
theorem hasOrderedFibrePairings_of_haiman {μ ν lam : YoungDiagram}
    {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (p : ChartRing lam →ₐ[ℂ] K) (p₁ : ChartRing μ →ₐ[ℂ] K) (p₂ : ChartRing ν →ₐ[ℂ] K)
    (h : Fintype.card (ι ⊕ κ) = lam.size) (h₁ : Fintype.card ι = μ.size)
    (h₂ : Fintype.card κ = ν.size) :
    HasOrderedFibrePairings (ι := ι) (κ := κ) p p₁ p₂ := by
  classical
  obtain ⟨B,hB,hU⟩ := orderedFibre_pairing (ι ⊕ κ) h p
  obtain ⟨C,hC,hV⟩ := orderedFibre_pairing ι h₁ p₁
  obtain ⟨D,hD,hW⟩ := orderedFibre_pairing κ h₂ p₂
  let := orderedSpectrumFibre_finite (ι := ι) p₁
  let E := orderedSpectrumFibreProductQuotientEquiv (ι := ι) (κ := κ) p₁ p₂
  let F := tensorMultiplicationPairing C D
  let T := E.toLinearEquiv.trans (F.trans E.toLinearEquiv.dualMap)
  refine ⟨B,T,fun g => orderedSign K (g.1.sumCongr g.2), ?_, ?_,
    fun g x y => hU (g.1.sumCongr g.2) x y, ?_⟩
  · exact fun f x y => hB (Ideal.Quotient.mk _ f) x y
  · intro f x y
    let a := Ideal.Quotient.mk (orderedSpectrumFibreProductIdeal ι κ p₁ p₂) f
    change F (E (a * x)) (E y) = F (E x) (E (a * y))
    rw [map_mul E, map_mul E]
    exact tensorMultiplicationPairing_mul C D hC hD _ _ _
  · intro g x y
    let u := orderedSpectrumFibreRelabel g.1 p₁
    let v := orderedSpectrumFibreRelabel g.2 p₂
    let w := Algebra.TensorProduct.congr u v
    change F (E (E.symm (w (E x)))) (E (E.symm (w (E y)))) =
      (orderedSign K (g.1.sumCongr g.2) : K) * F (E x) (E y)
    rw [E.apply_symm_apply, E.apply_symm_apply, orderedSign_sumCongr, Units.val_mul]
    exact tensorMultiplicationPairing_congr C D u v _ _ (hV g.1) (hW g.2) _ _

end
end UnionCorr.Isospectral
