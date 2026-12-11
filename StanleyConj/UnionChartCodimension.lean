import StanleyConj.UnionChartComponent
import StanleyConj.UnionAffineCodimension
import StanleyConj.UnionCycleCollision
import StanleyConj.UnionKernelRegularity

/-!
# Codimension of cycle addition in the triple Hilbert chart

The reduced Hilbert charts are integral. Their product is irreducible and
has dimension at least the sum of the three chart dimensions. Thus the
cycle-addition dimension bound supplies a height bound at every prime, even
when the given chart-ring presentation has nilpotents.
-/

open MvPolynomial Algebra.TensorProduct
open scoped TensorProduct
namespace UnionCorr.Isospectral
noncomputable section
set_option maxSynthPendingDepth 6

/-- The product of two integral affine schemes over an algebraically closed
field is integral when one factor is of finite type. For two nonzero tensor
functions a closed point of that factor preserves a nonzero coefficient of
each, so their product is nonzero in the other domain. -/
private theorem tensorDomain_of_algClosed (K A B : Type) [Field K] [IsAlgClosed K]
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra K A] [Algebra K B]
    [Algebra.FiniteType K B] : IsDomain (A ⊗[K] B) := by
  classical
  have detect (b : B) (hb : b ≠ 0) : ∃ z : B →ₐ[K] K, z b ≠ 0 := by
    by_contra! h
    exact hb (eq_zero_of_algHom_eval_zero b h)
  let ev (z : B →ₐ[K] K) := Algebra.TensorProduct.lift (AlgHom.id K A) ((Algebra.ofId K A).comp z)
    (fun _ _ => Commute.all _ _)
  obtain ⟨z₀,_⟩ := detect 1 one_ne_zero
  let : Nontrivial (A ⊗[K] B) := (ev z₀).toRingHom.domain_nontrivial
  let b := Module.Free.chooseBasis K A
  let T := TensorProduct.equivFinsuppOfBasisLeft (N := B) b
  have hc (z : B →ₐ[K] K) (i) (u : A ⊗[K] B) : z (T u i) = b.repr (ev z u) i := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a y =>
      simp [T, ev, mul_comm a, ← Algebra.smul_def, smul_eq_mul, mul_comm (z y)]
    | add x y hx hy => simp [hx, hy]
  have coeff_ne (u : A ⊗[K] B) (hu : u ≠ 0) : ∃ i, T u i ≠ 0 := by
    by_contra! h
    exact hu (T.injective (by ext i; simp [h]))
  have : NoZeroDivisors (A ⊗[K] B) := ⟨by
    intro x y hxy
    by_contra! h
    obtain ⟨i,hi⟩ := coeff_ne x h.1
    obtain ⟨j,hj⟩ := coeff_ne y h.2
    obtain ⟨z,hz⟩ := detect _ (mul_ne_zero hi hj)
    rw [map_mul, mul_ne_zero_iff] at hz
    have h := congrArg (ev z) hxy
    rw [map_mul, map_zero, mul_eq_zero] at h
    rcases h with hx | hy
    · exact hz.1 (by rw [hc, hx, map_zero, Finsupp.zero_apply])
    · exact hz.2 (by rw [hc, hy, map_zero, Finsupp.zero_apply])⟩
  exact NoZeroDivisors.to_isDomain _

/-- If the nilradical of each affine factor is prime, the product also has
prime nilradical over an algebraically closed field. The product-ideal
comparison identifies the reduction with the tensor of the reduced domains. -/
private theorem nilradical_prime_tensor (K A B : Type) [Field K] [IsAlgClosed K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K B]
    (hA : (⊥ : Ideal A).radical.IsPrime) (hB : (⊥ : Ideal B).radical.IsPrime) :
    (⊥ : Ideal (A ⊗[K] B)).radical.IsPrime := by
  let e := productIdealQuotientEquiv (K := K) (⊥ : Ideal A).radical (⊥ : Ideal B).radical
  let := tensorDomain_of_algClosed K (A ⧸ (⊥ : Ideal A).radical) (B ⧸ (⊥ : Ideal B).radical)
  have h := productIdeal_radical (K := K) (⊥ : Ideal A) (⊥ : Ideal B)
  rw [show productIdeal (K := K) (⊥ : Ideal A) (⊥ : Ideal B) = ⊥ by simp [productIdeal]] at h
  rw [h, ← Ideal.Quotient.isDomain_iff_prime]
  exact e.toRingEquiv.isDomain_iff.mpr inferInstance

/-- The ambient triple chart has a single irreducible component, including
when one of the labels is the empty partition. This is the product form of
the irreducibility statement in Haiman, Proposition 3.2.2 (Fogarty). -/
theorem nilradical_prime_tripleChart (μ ν lam : YoungDiagram) :
    (⊥ : Ideal (TripleChartRing μ ν lam)).radical.IsPrime := by
  have h (σ : YoungDiagram) : (⊥ : Ideal (ChartRing σ)).radical.IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp (reducedChartRing_isDomain σ)
  exact nilradical_prime_tensor ℂ _ _ (nilradical_prime_tensor ℂ _ _ (h μ) (h ν)) (h lam)

/-- The ambient triple chart has dimension twice the sum of the three
lengths. In particular its dimension is `4N` for matching sizes. -/
theorem ringKrullDim_tripleChart_eq (μ ν lam : YoungDiagram) :
    ringKrullDim (TripleChartRing μ ν lam) = ((2 * (μ.size + ν.size + lam.size) : ℕ) : WithBot ℕ∞) := by
  let : Algebra.FiniteType ℂ (PairChartRing μ ν) := Algebra.FiniteType.trans (S := ChartRing μ) inferInstance inferInstance
  have nontriv (σ : YoungDiagram) : Nontrivial (ChartRing σ) :=
    (genericConfigurationChart σ).toRingHom.domain_nontrivial
  let := nontriv μ
  let := nontriv ν
  let := nontriv lam
  have h (σ : YoungDiagram) : (⊥ : Ideal (ChartRing σ)).radical.IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp (reducedChartRing_isDomain σ)
  let hp : (⊥ : Ideal (PairChartRing μ ν)).radical.IsPrime := nilradical_prime_tensor ℂ _ _ (h μ) (h ν)
  let : Nontrivial (PairChartRing μ ν) :=
    (Ideal.Quotient.mk (⊥ : Ideal (PairChartRing μ ν)).radical).domain_nontrivial
  rw [Geo.KrullAux.ringKrullDim_tensorProduct ℂ (PairChartRing μ ν) (ChartRing lam),
    Geo.KrullAux.ringKrullDim_tensorProduct ℂ (ChartRing μ) (ChartRing ν)]
  simp only [ringKrullDim_chart_eq, Nat.mul_add, Nat.cast_add]

/-- A prime in the triple chart has height at least `m` if its closure has
dimension at most `n` and `m+n` fits in the ambient dimension. The reduction
is integral, so the same component supplies this estimate at every prime. -/
private theorem tripleChart_height_ge_of_dimension {μ ν lam : YoungDiagram}
    (p : PrimeSpectrum (TripleChartRing μ ν lam)) (m n : ℕ)
    (hm : m + n ≤ 2 * (μ.size + ν.size + lam.size))
    (hd : ringKrullDim (TripleChartRing μ ν lam ⧸ p.asIdeal) ≤ (n : WithBot ℕ∞)) : (m : ℕ∞) ≤ p.asIdeal.height := by
  let A := TripleChartRing μ ν lam
  let : Algebra.FiniteType ℂ (PairChartRing μ ν) := Algebra.FiniteType.trans (S := ChartRing μ) inferInstance inferInstance
  let : Algebra.FiniteType ℂ A := Algebra.FiniteType.trans (S := PairChartRing μ ν) inferInstance inferInstance
  have hp := nilradical_prime_tripleChart μ ν lam
  apply height_ge_of_component_dimension ℂ A (I := (⊥ : Ideal A).radical)
    (p.isPrime.isRadical.radical_le_iff.mpr bot_le) m n _ hd
  rw [ringKrullDim_reduction_eq, ringKrullDim_tripleChart_eq]
  exact_mod_cast hm

/-- At every closed point of a triple chart, the local dimension is twice the sum
of the three lengths. The unique irreducible component has this dimension and
the closed point has dimension zero. This supplies the dimension side of the
regularity test even at collisions, in every degree. Compare Fogarty's dimension
formula as recorded in Haiman (2001), Proposition 3.2.2. -/
theorem ringKrullDim_tripleChart_atMaximal {μ ν lam : YoungDiagram}
    (m : Ideal (TripleChartRing μ ν lam)) [m.IsMaximal] :
    ringKrullDim (Localization.AtPrime m) = ((2 * (μ.size + ν.size + lam.size) : ℕ) : WithBot ℕ∞) := by
  let := Ideal.Quotient.field m
  have hl := tripleChart_height_ge_of_dimension (p := ⟨m, inferInstance⟩)
    (2 * (μ.size + ν.size + lam.size)) 0 (by omega) (by simp [ringKrullDim_eq_zero_of_field])
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)]
  apply le_antisymm
  · exact Ideal.height_le_ringKrullDim_of_isPrime.trans (ringKrullDim_tripleChart_eq μ ν lam).le
  · exact WithBot.coe_le_coe.mpr hl

/-- Regularity at an arbitrary closed point of the ambient triple chart is
equivalent to the expected upper bound on cotangent dimension. The reverse
dimension bound holds automatically by Krull's height theorem. For matching
lengths this leaves the upper bound `4 * |λ|` uniformly for all triples. -/
theorem regular_tripleChart_atMaximal_iff_cotangent_le {μ ν lam : YoungDiagram}
    (m : Ideal (TripleChartRing μ ν lam)) [m.IsMaximal] :
    IsRegularLocalRing (Localization.AtPrime m) ↔
      Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime m))
        (IsLocalRing.CotangentSpace (Localization.AtPrime m)) ≤ 2 * (μ.size + ν.size + lam.size) := by
  let A := TripleChartRing μ ν lam
  let : Algebra.FiniteType ℂ (PairChartRing μ ν) :=
    Algebra.FiniteType.trans (S := ChartRing μ) inferInstance inferInstance
  let : Algebra.FiniteType ℂ A := Algebra.FiniteType.trans (S := PairChartRing μ ν) inferInstance inferInstance
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace, ringKrullDim_tripleChart_atMaximal]
  constructor
  · intro h
    exact_mod_cast h.le
  · intro h
    apply le_antisymm
    · exact_mod_cast h
    · rw [← ringKrullDim_tripleChart_atMaximal m, ← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
      exact ringKrullDim_le_spanFinrank_maximalIdeal _

/-- At every prime of cycle addition the ambient height is at least twice the
output length. For matching sizes this is `2N`. The prime closure has
dimension at most `2(r+s)` by the punctual-stratum estimate. -/
theorem height_tripleChartCycleAddition_ge {μ ν lam : YoungDiagram}
    (p : PrimeSpectrum (TripleChartRing μ ν lam)) (hc : tripleChartCycleAdditionIdeal μ ν lam ≤ p.asIdeal) :
    (2 * lam.size : ℕ) ≤ p.asIdeal.height := by
  apply tripleChart_height_ge_of_dimension p _ (2 * (μ.size + ν.size)) (by omega)
  exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hc) (Ideal.Quotient.factor_surjective hc)).trans
    (ringKrullDim_tripleChartCycleAddition_le μ ν lam)

/-- In positive total input length, any prime where the cycles add and the
input supports meet has ambient height at least `2|λ|+1`. This is the strict
codimension estimate on the collision boundary. -/
theorem height_cycleAddition_collision_ge {μ ν lam : YoungDiagram}
    (p : PrimeSpectrum (TripleChartRing μ ν lam)) (hN : 0 < μ.size + ν.size)
    (hc : tripleChartCycleAdditionIdeal μ ν lam ≤ p.asIdeal)
    (ho : inputCollisionIdeal (tripleChartFirst μ ν lam) (tripleChartSecond μ ν lam) ≤ p.asIdeal) :
    (2 * lam.size + 1 : ℕ) ≤ p.asIdeal.height := by
  apply tripleChart_height_ge_of_dimension p _ (2 * (μ.size + ν.size) - 1) (by omega)
  have h := sup_le hc ho
  exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)).trans
    (ringKrullDim_cycleAddition_collision_le μ ν lam)

section Localization
variable {μ ν lam : YoungDiagram} {ι κ S : Type} [Fintype ι] [Fintype κ]
local notation "A" => TripleChartRing μ ν lam
variable [CommRing S] [Algebra ℂ S]
local notation "g" => IsScalarTower.toAlgHom ℂ A S
local notation "p₁" => AlgHom.comp g (tripleChartFirst μ ν lam)
local notation "p₂" => AlgHom.comp g (tripleChartSecond μ ν lam)
local notation "p₃" => AlgHom.comp g (tripleChartOutput μ ν lam)

/-- The cycle-addition ideal on the universal chart specializes to the
trace equations of the three pulled-back families over any affine base. -/
theorem map_tripleChartCycleAdditionIdeal (z : TripleChartRing μ ν lam →ₐ[ℂ] S) :
    (tripleChartCycleAdditionIdeal μ ν lam).map z.toRingHom =
      (cycleAdditionIdeal μ ν lam).map (aeval (tripleFamilyCoordinates
        (z.comp (tripleChartOutput μ ν lam)) (z.comp (tripleChartFirst μ ν lam))
        (z.comp (tripleChartSecond μ ν lam)))).toRingHom := by
  rw [tripleChartCycleAdditionIdeal, Ideal.map_map]
  let a := aeval (R := ℂ) (tripleFamilyCoordinates (tripleChartOutput μ ν lam)
    (tripleChartFirst μ ν lam) (tripleChartSecond μ ν lam))
  have he : z.comp a = aeval (tripleFamilyCoordinates (z.comp (tripleChartOutput μ ν lam))
      (z.comp (tripleChartFirst μ ν lam)) (z.comp (tripleChartSecond μ ν lam))) := by
    apply MvPolynomial.algHom_ext
    rintro (v | v | v) <;> simp only [a, AlgHom.comp_apply, aeval_X] <;> rfl
  change (cycleAdditionIdeal μ ν lam).map (z.comp a).toRingHom = _
  rw [he]

/-- On any regular localization of the triple Hilbert chart where the ordered
algebras are free, the dual restriction kernel is exact in positive degrees
when the output length is the total label count. Localization preserves the
heights of primes, so the cycle height theorem supplies the depth required
by Peskine–Szpiro acyclicity. -/
theorem localizedTripleKernel_exact_of_regular [Algebra (TripleChartRing μ ν lam) S]
    [IsScalarTower ℂ (TripleChartRing μ ν lam) S] [IsRegularRing S]
    (U : Submonoid (TripleChartRing μ ν lam)) [IsLocalization U S]
    [Module.Free S (MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p₃)]
    [Module.Free S (MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)]
    (hN : Fintype.card ι + Fintype.card κ = lam.size) (n : ℕ) (hn : 0 < n) :
    (orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p₃ p₁ p₂).ExactAt n := by
  apply orderedDualKernel_exact_of_cycle_height p₃ p₁ p₂ _ n hn
  intro q hq
  refine ⟨inferInstance, ?_⟩
  rw [hN, ← IsLocalization.height_under U q.asIdeal]
  apply height_tripleChartCycleAddition_ge (PrimeSpectrum.comap (algebraMap A S) q)
  exact Ideal.map_le_iff_le_comap.mp ((map_tripleChartCycleAdditionIdeal g).symm ▸ hq)

variable [Algebra (TripleChartRing μ ν lam) S] [IsScalarTower ℂ (TripleChartRing μ ν lam) S]
variable [IsRegularRing S] (U : Submonoid (TripleChartRing μ ν lam)) [hU : IsLocalization U S]
include hU
variable [Module.Free S (MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) ((IsScalarTower.toAlgHom ℂ (TripleChartRing μ ν lam) S).comp (tripleChartOutput μ ν lam)))]
variable [Module.Free S (MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸ orderedSpectrumFibreProductIdeal ι κ ((IsScalarTower.toAlgHom ℂ (TripleChartRing μ ν lam) S).comp (tripleChartFirst μ ν lam)) ((IsScalarTower.toAlgHom ℂ (TripleChartRing μ ν lam) S).comp (tripleChartSecond μ ν lam)))]
local notation "L" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p₃ p₁ p₂
local notation "B" => Ideal.map (algebraMap A S) (inputCollisionIdeal (tripleChartFirst μ ν lam) (tripleChartSecond μ ν lam))

/-- Every associated prime of zeroth homology on a regular free localization
has height exactly twice the output length. In positive total input length
it lies off the collision boundary. This excludes embedded associated points
on that boundary as well as irreducible components supported there. -/
theorem associatedPrime_orderedDualH0_height_and_disjoint
    (hN : Fintype.card ι + Fintype.card κ = lam.size) (hpos : 0 < μ.size + ν.size)
    (q : PrimeSpectrum S) (ha : q.asIdeal ∈ associatedPrimes S ((L).homology 0)) :
    q.asIdeal.height = (2 * lam.size : ℕ) ∧ ¬ B ≤ q.asIdeal := by
  let p := PrimeSpectrum.comap (algebraMap A S) q
  have hcycle : tripleChartCycleAdditionIdeal μ ν lam ≤ p.asIdeal := by
    apply (Ideal.map_le_iff_le_comap (f := (g).toRingHom)).mp
    rw [map_tripleChartCycleAdditionIdeal]
    exact (map_cycleAdditionIdeal_le_orderedDualKernel_annihilator p₃ p₁ p₂ 0).trans
      (by simpa only [Submodule.annihilator_top] using ha.annihilator_le)
  have hh : p.asIdeal.height = q.asIdeal.height := IsLocalization.height_under U q.asIdeal
  have hub := height_le_of_associatedPrime_orderedDualH0 p₃ p₁ p₂ q ha
    (localizedTripleKernel_exact_of_regular U hN)
  rw [hN] at hub
  have he := hub.antisymm ((height_tripleChartCycleAddition_ge p hcycle).trans_eq hh)
  refine ⟨he, fun ho => ?_⟩
  have hbad := height_cycleAddition_collision_ge p hpos hcycle (Ideal.map_le_iff_le_comap.mp ho)
  rw [hh, he] at hbad
  have : 2 * lam.size + 1 ≤ 2 * lam.size := by exact_mod_cast hbad
  omega

/-- On a regular free localization in positive total length the annihilator
of zeroth homology is saturated with respect to the collision ideal. A scalar
whose product with every element of a power of the boundary ideal annihilates
the module already annihilates it. This tests scheme-theoretic equations
across collisions. -/
theorem orderedDualH0_annihilator_colon_collision
    (hN : Fintype.card ι + Fintype.card κ = lam.size) (hpos : 0 < μ.size + ν.size) (k : ℕ) :
    (Module.annihilator S ((L).homology 0)).colon ((B ^ k : Ideal S) : Set S) =
      Module.annihilator S ((L).homology 0) := by
  apply le_antisymm
  · intro a ha
    apply Module.mem_annihilator.mpr
    intro x
    by_contra hx
    obtain ⟨P, hP, hax⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing S (a • x) hx
    let q : PrimeSpectrum S := ⟨P,hP.isPrime⟩
    obtain ⟨b,hb,hout⟩ := Set.not_subset.mp
      (associatedPrime_orderedDualH0_height_and_disjoint U hN hpos q hP).2
    apply hout
    apply hP.isPrime.mem_of_pow_mem k
    apply hax
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_smul, mul_comm]
    exact Module.mem_annihilator.mp (Submodule.mem_colon.mp ha (b^k) (Ideal.pow_mem_pow hb k)) x
  · intro a ha
    exact Submodule.mem_colon.mpr fun b _ => Ideal.mul_mem_right _ _ ha

end Localization
end
end UnionCorr.Isospectral
