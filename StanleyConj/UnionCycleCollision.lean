import StanleyConj.UnionCycleStratumDimension

/-!
# Dimension of the shared-support boundary

The common subscheme of the two universal plane families is finite over their
base. Its closed image is the locus where the input supports meet. A geometric
point above a prime in this image has a positive shared multiplicity, so on
cycle addition the dimension drops from `2N` to at most `2N - 1`. This puts the
generic points of all components of dimension `2N` on the disjoint-input open
for positive total length.
-/

open MvPolynomial
namespace UnionCorr.Isospectral
noncomputable section
set_option maxSynthPendingDepth 6

/-- Two products of punctual factors at residue-distinct sections are comaximal
when no section has positive length in both. A linear coordinate separates
the two sets of labels and its two characteristic equations generate the unit ideal. -/
theorem isCoprime_movingPunctualProducts {R : Type*} [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    {k : ℕ} (P : Fin k → Fin 2 → R) (hP : Function.Injective (fun i => IsLocalRing.residue R ∘ P i))
    (a b : Fin k → ℕ) (U : (i : Fin k) → punctualSpectrumFamilies (0 : Fin 2 → R) (a i))
    (V : (i : Fin k) → punctualSpectrumFamilies (0 : Fin 2 → R) (b i))
    (h : ∀ i, ¬ (0 < a i ∧ 0 < b i)) :
    IsCoprime (movingPunctualProduct P (fun i => (U i).val))
      (movingPunctualProduct P (fun i => (V i).val)) := by
  let A := fun z : (i : Fin k) × Fin (a i) => P z.1
  let B := fun z : (i : Fin k) × Fin (b i) => P z.1
  obtain ⟨c,hc⟩ := exists_separating_linear ℂ A B (by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    have hij : i = j := hP he
    subst j
    exact h i ⟨Nat.zero_lt_of_lt u.isLt, Nat.zero_lt_of_lt v.isLt⟩)
  let f : MvPolynomial (Fin 2) R := X 0 + C (algebraMap ℂ R c) * X 1
  rw [movingPunctualProduct_eq_grouped P a hP U, movingPunctualProduct_eq_grouped P b hP V]
  let U' := (groupedSpectrumEquivPunctual P a hP).symm
    (fun i => (punctualSpectrumOriginEquiv (P i) (a i)).symm (U i))
  let V' := (groupedSpectrumEquivPunctual P b hP).symm
    (fun i => (punctualSpectrumOriginEquiv (P i) (b i)).symm (V i))
  exact isCoprime_of_mem (isCoprime_blockEquation f A B hc) (U'.property.blockEquation_mem f)
    (V'.property.blockEquation_mem f)

/-- At a geometric point of cycle addition where the input ideals are not
comaximal, the point closure has dimension at most `2N - 1` in the triple chart.
The common support forces a positive term in the shared-support count. -/
theorem cycleAddition_pointClosure_dimension_of_collision {α β γ : YoungDiagram}
    {F : Type*} [Field F] [IsAlgClosed F] [Algebra ℂ F] [CharZero F]
    (z : TripleChartRing α β γ →ₐ[ℂ] F)
    (hc : tripleChartCycleAdditionIdeal α β γ ≤ RingHom.ker z.toRingHom)
    (hcol : ¬ IsCoprime (chartFamilyEquiv α (z.comp (tripleChartFirst α β γ))).val
      (chartFamilyEquiv β (z.comp (tripleChartSecond α β γ))).val) :
    ringKrullDim (TripleChartRing α β γ ⧸ RingHom.ker z.toRingHom) ≤
      ((2*(α.size + β.size) - 1 : ℕ) : WithBot ℕ∞) := by
  classical
  obtain ⟨k, μ, ν, ρ, q, hinj, hI, _, hd⟩ := cycleAddition_pointClosure_dimension z
    (chartSupportCycle_add_of_tripleChartCycleAdditionIdeal_le_ker z hc)
  let D := cycleStratumChartPoints μ ν ρ q
  have hs : (Finset.univ.filter (fun i => 0 < (μ i).size ∧ 0 < (ν i).size)).Nonempty := by
    by_contra he
    apply hcol
    have hP : Function.Injective (fun i => IsLocalRing.residue F ∘ D.1 i) := fun i j h =>
      hinj (funext fun v => (IsLocalRing.residue F).injective (congrFun h v))
    have hh := isCoprime_movingPunctualProducts D.1 hP (fun i => (μ i).size) (fun i => (ν i).size)
      (fun i => (D.2.1 i).val) (fun i => (D.2.2.1 i).val)
      (fun i h => he ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
    change IsCoprime (cycleStratumFamilyIdeals μ ν ρ q).1 (cycleStratumFamilyIdeals μ ν ρ q).2.1 at hh
    rwa [hI] at hh
  exact hd.trans (Nat.cast_le.mpr (Nat.sub_le_sub_left (Finset.card_pos.mpr hs) _))

section Boundary
variable {R : Type} [CommRing R] [Algebra ℂ R] {α β : YoungDiagram}
variable (p₁ : ChartRing α →ₐ[ℂ] R) (p₂ : ChartRing β →ₐ[ℂ] R)

/-- The coordinate algebra of the common subscheme of the input plane families.
It is a quotient of the first finite family algebra by the second family's equations. -/
abbrev commonInputAlgebra := MvPolynomial (Fin 2) R ⧸
  ((chartFamilyEquiv α p₁).val ⊔ (chartFamilyEquiv β p₂).val)

/-- The common subscheme is finite over its base, including where either
input is nonreduced. -/
instance commonInputAlgebra_finite : Module.Finite R (commonInputAlgebra p₁ p₂) := by
  let I := (chartFamilyEquiv α p₁).val
  let J := (chartFamilyEquiv β p₂).val
  let : Module.Finite R (MvPolynomial (Fin 2) R ⧸ I) :=
    Module.Finite.of_basis (Module.Basis.mk (chartFamilyEquiv α p₁).property.1 (chartFamilyEquiv α p₁).property.2.ge)
  let h : I ≤ I ⊔ J := le_sup_left
  exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ R h).toLinearMap (Ideal.Quotient.factor_surjective h)

/-- The ideal of the scheme-theoretic image of the common input subscheme in the
base. Since the morphism is finite, its underlying closed set consists of the
primes over which the two input supports meet. -/
def inputCollisionIdeal : Ideal R := RingHom.ker (algebraMap R (commonInputAlgebra p₁ p₂))

/-- Outside the closed image of the common input subscheme, specialization
to a field gives comaximal input ideals. A coefficient in the collision
ideal that remains nonzero specializes to a unit in the sum of the ideals. -/
theorem isCoprime_of_inputCollisionIdeal_not_le_ker {F : Type*} [Field F] [Algebra ℂ F]
    (z : R →ₐ[ℂ] F) (h : ¬ inputCollisionIdeal p₁ p₂ ≤ RingHom.ker z.toRingHom) :
    IsCoprime (chartFamilyEquiv α (z.comp p₁)).val (chartFamilyEquiv β (z.comp p₂)).val := by
  obtain ⟨r,hr,hn⟩ := Set.not_subset.mp h
  have hm : C r ∈ (chartFamilyEquiv α p₁).val ⊔ (chartFamilyEquiv β p₂).val :=
    Ideal.Quotient.eq_zero_iff_mem.mp hr
  have hg := Ideal.mem_map_of_mem (MvPolynomial.map z.toRingHom) hm
  rw [map_C, Ideal.map_sup, ← chartFamilyEquiv_comp, ← chartFamilyEquiv_comp] at hg
  exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.eq_top_of_isUnit_mem _ hg
    ((isUnit_iff_ne_zero.mpr (show z r ≠ 0 from hn)).map (C : F →+* MvPolynomial (Fin 2) F)))

/-- A prime of the shared-support locus admits a geometric point at which the
specialized input ideals share a zero. Lying over for the finite common
subscheme supplies a lift of the very same prime, including generic primes. -/
theorem exists_geometricPoint_of_inputCollisionIdeal_le (p : PrimeSpectrum R)
    (hp : inputCollisionIdeal p₁ p₂ ≤ p.asIdeal) :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra ℂ F) (_ : CharZero F)
      (z : R →ₐ[ℂ] F), RingHom.ker z.toRingHom = p.asIdeal ∧
        ¬ IsCoprime (chartFamilyEquiv α (z.comp p₁)).val (chartFamilyEquiv β (z.comp p₂)).val := by
  let B := commonInputAlgebra p₁ p₂
  let I := (chartFamilyEquiv α p₁).val ⊔ (chartFamilyEquiv β p₂).val
  obtain ⟨q, _, hq, hcomap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal (⊥ : Ideal B)
    (by rwa [← RingHom.ker_eq_comap_bot])
  obtain ⟨F, _, _, _, _, g, hg⟩ := exists_geometricPoint_with_ker (⟨q,hq⟩ : PrimeSpectrum B)
  change RingHom.ker g.toRingHom = q at hg
  let z := g.comp (IsScalarTower.toAlgHom ℂ R B)
  have hz : RingHom.ker z.toRingHom = p.asIdeal := by
    rw [← hcomap, ← hg]
    rfl
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,z,hz,?_⟩
  let w := g.toRingHom.comp (Ideal.Quotient.mk I)
  let P (i : Fin 2) := w (X i)
  have hP : (eval P).comp (MvPolynomial.map z.toRingHom) = w := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, map_C, eval_C]
      rfl
    · intro i
      simp [P]
  have hmap : I.map (MvPolynomial.map z.toRingHom) ≤ RingHom.ker (eval P) := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    change ((eval P).comp (MvPolynomial.map z.toRingHom)) f = 0
    rw [hP]
    exact (congrArg g (Ideal.Quotient.eq_zero_iff_mem.mpr hf)).trans (map_zero g)
  intro h
  dsimp only [I] at hmap
  rw [Ideal.map_sup, ← chartFamilyEquiv_comp, ← chartFamilyEquiv_comp, h.sup_eq] at hmap
  exact (RingHom.ker_ne_top (eval P)) (top_unique hmap)

end Boundary

/-- The part of the triple Hilbert chart with additive cycles and intersecting
input supports has dimension at most `2N - 1`. The estimate is on the closed
subscheme defined by the sum of the cycle and collision ideals. -/
theorem ringKrullDim_cycleAddition_collision_le (α β γ : YoungDiagram) :
    ringKrullDim (TripleChartRing α β γ ⧸
      (tripleChartCycleAdditionIdeal α β γ ⊔
        inputCollisionIdeal (tripleChartFirst α β γ) (tripleChartSecond α β γ))) ≤
      ((2*(α.size + β.size) - 1 : ℕ) : WithBot ℕ∞) := by
  apply ringKrullDim_quotient_le_of_prime
  intro p hp
  obtain ⟨F, _, _, _, _, z, hz, hcol⟩ := exists_geometricPoint_of_inputCollisionIdeal_le
    (tripleChartFirst α β γ) (tripleChartSecond α β γ) p (le_sup_right.trans hp)
  have hc : tripleChartCycleAdditionIdeal α β γ ≤ RingHom.ker z.toRingHom :=
    hz.symm ▸ le_sup_left.trans hp
  have hb := cycleAddition_pointClosure_dimension_of_collision z hc hcol
  rw [hz] at hb
  exact hb

/-- In positive total length, a prime of the cycle-addition locus whose closure
has dimension at least `2N` lies in the disjoint-input open. This applies to
the generic point of every component of dimension `2N`. -/
theorem inputCollisionIdeal_not_le_of_full_dimension {α β γ : YoungDiagram}
    (p : PrimeSpectrum (TripleChartRing α β γ))
    (hN : 0 < α.size + β.size) (hc : tripleChartCycleAdditionIdeal α β γ ≤ p.asIdeal)
    (hd : ((2 * (α.size + β.size) : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (TripleChartRing α β γ ⧸ p.asIdeal)) :
    ¬ inputCollisionIdeal (tripleChartFirst α β γ) (tripleChartSecond α β γ) ≤ p.asIdeal := by
  intro ho
  have h := sup_le hc ho
  have hb := ringKrullDim_le_of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)
  have hn : 2 * (α.size + β.size) ≤ 2 * (α.size + β.size) - 1 :=
    Nat.cast_le.mp (hd.trans (hb.trans (ringKrullDim_cycleAddition_collision_le α β γ)))
  omega

end
end UnionCorr.Isospectral
