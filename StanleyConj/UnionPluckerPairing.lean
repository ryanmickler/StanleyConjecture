import StanleyConj.UnionGorensteinHaiman
import StanleyConj.UnionKernelUnion
import StanleyConj.UnionPluckerSection
import StacksFrontier.RingTheory.Smooth.Reduced

/-!
# One functional gives the equations of the union

This is step 1 of the proof in `notes/grojnowski_union/grassmannian_section.md`. Fix an output point
and two input points over a complex algebra. The ordered algebra of a point is the coordinate ring
of its fibre in the ordered cover of the Hilbert scheme. Its alternation `familyAlternant` sends a
product of one polynomial at each label to the determinant of their coordinates. Haiman's flatness
theorem and perfect pairing show that every linear functional on the ordered algebra is
multiplication by an element followed by the alternation (`familyPairing_surjective`).

The functional `inputAlternant` is the product of the alternations of the two inputs. Over a local
algebra, its values on the relations of the ordered output generate the same ideal as the equations
of the union at the triple (`alternantIdeal_eq_union`). This is an equality of ideals, not only of
their radicals. So the triple lies on the union correspondence if and only if `inputAlternant` is
defined on the ordered output (`hasUnionInputs_iff`).
-/

open MvPolynomial
open scoped TensorProduct

namespace UnionCorr.Plucker
open Isospectral
noncomputable section

set_option maxSynthPendingDepth 6
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

section Dual

/-- Let `M` be a finite projective `R`-module with a pairing that represents every linear functional
on `M`. Then the pairing induced on the base change `N` of `M` to `S` represents every linear
functional on `N`. The restriction of such a functional to `M` is a sum of functionals on `M` with
coefficients in `S`. -/
theorem pairing_surjective_of_baseChange {R S M N : Type} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    {j : M →ₗ[R] N} (hj : IsBaseChange S j)
    (B : M →ₗ[R] Module.Dual R M) (C : N →ₗ[S] Module.Dual S N)
    (hB : Function.Surjective B)
    (h : ∀ x y, C (j x) (j y) = algebraMap R S (B x y)) :
    Function.Surjective C := by
  intro l
  obtain ⟨z, hz⟩ := dualTensorHom_bijective.surjective ((l.restrictScalars R).comp j)
  suffices ∃ x, ∀ y, C x (j y) = dualTensorHom R M S z y by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hj.algHom_ext _ _ fun y => by rw [hx, hz]; rfl⟩
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, fun y => by simp⟩
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨w, hw⟩ := hb
    exact ⟨x + w, fun y => by simp only [map_add, LinearMap.add_apply, hx, hw]⟩
  | tmul f s =>
    obtain ⟨x, rfl⟩ := hB f
    refine ⟨s • j x, fun y => ?_⟩
    rw [map_smul, LinearMap.smul_apply, h, dualTensorHom_apply, smul_eq_mul,
      Algebra.smul_def, mul_comm]

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- The linear functional on the tensor product whose value on a pure
tensor is the product of the two given values. -/
def productFunctional (u : Module.Dual R A) (v : Module.Dual R B) :
    Module.Dual R (A ⊗[R] B) :=
  TensorProduct.lift (dualTensorHom R A (Module.Dual R B) (u ⊗ₜ[R] v))

/-- Suppose that multiplication followed by `u` represents every linear functional on `A`, and that
multiplication followed by `v` represents every one on `B`. Then multiplication followed by
`productFunctional u v` represents every linear functional on `A ⊗ B`. Only `A` has to be finite
projective. -/
theorem productFunctional_surjective [Module.Finite R A] [Module.Projective R A]
    (u : Module.Dual R A) (v : Module.Dual R B)
    (U : A →ₗ[R] Module.Dual R A) (V : B →ₗ[R] Module.Dual R B)
    (hu : ∀ x y, U x y = u (x * y)) (hv : ∀ x y, V x y = v (x * y))
    (hU : Function.Surjective U) (hV : Function.Surjective V)
    (l : Module.Dual R (A ⊗[R] B)) :
    ∃ x, ∀ y, l y = productFunctional u v (x * y) := by
  obtain ⟨f, rfl⟩ := (TensorProduct.lift.equiv (.id R) A B R).surjective l
  obtain ⟨z, rfl⟩ := dualTensorHom_bijective.surjective f
  obtain ⟨x, rfl⟩ := TensorProduct.map_surjective hU hV z
  refine ⟨x, fun y => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, mul_add, hc, hd]
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      change U a c * V b d = u (a * c) * v (b * d)
      rw [hu, hv]

end Dual

section Families

variable {μ ν lam : YoungDiagram} {R : Type} [CommRing R] [Algebra ℂ R]

/-- The coordinate ring of a monomial chart is reduced. It embeds in the coordinate ring of the
triple chart, which is smooth over the complex numbers, by the first projection. The diagonal gives
a left inverse. -/
theorem chartRing_isReduced (μ : YoungDiagram) : IsReduced (ChartRing μ) := by
  let := smooth_tripleChart μ μ μ
  let := Algebra.isReduced_of_smooth ℂ (TripleChartRing μ μ μ)
  let p := AlgHom.id ℂ (ChartRing μ)
  have hi : Function.LeftInverse (tripleChartEvaluation p p p) (tripleChartFirst μ μ μ) :=
    fun x => AlgHom.congr_fun (tripleChartEvaluation_factors p p p).1 x
  exact isReduced_of_injective (tripleChartFirst μ μ μ) hi.injective

/-- A homomorphism from the chart ring kills its nilradical, which is zero. -/
private theorem radical_le_ker (p : ChartRing μ →ₐ[ℂ] R) :
    (⊥ : Ideal (ChartRing μ)).radical ≤ RingHom.ker p.toRingHom := by
  let := chartRing_isReduced μ
  rintro a ⟨n, hn⟩
  rw [(show IsNilpotent a from ⟨n, Ideal.mem_bot.mp hn⟩).eq_zero]
  exact Submodule.zero_mem _

variable (p : ChartRing μ →ₐ[ℂ] R) (h0 : (0, 0) ∈ μ.cells)
local notation "A" => (MvPolynomial (Cell μ × Fin 2) R ⧸ orderedSpectrumFibreIdeal μ (Cell μ) p)

/-- The alternation on the ordered algebra of a chart point over any complex algebra. On a product
of one polynomial at each label it is the determinant of their coordinates
(`familyAlternant_labelledProduct`). It extends `Isospectral.orderedAlternant` to algebras with
nilpotent elements, because the chart ring is reduced. -/
def familyAlternant : Module.Dual R A :=
  ((orderedSpectrumFibreIdeal μ (Cell μ) p).restrictScalars R).liftQ
    (orderedAlternatingCoefficient (chartHomEquiv μ p).2 h0)
    (fun f hf => orderedAlternatingCoefficient_vanishes_on_family p (radical_le_ker p) h0 f hf)

/-- The pairing on the ordered algebra that multiplies two elements and applies the alternation. -/
def familyPairing : A →ₗ[R] Module.Dual R A :=
  (LinearMap.llcomp R A A R (familyAlternant p h0)).comp (LinearMap.mul R A)

/-- Over every complex algebra, each linear functional on the ordered algebra is multiplication by
an element followed by the alternation. The ordered algebra is finite and flat over the chart, so
Haiman's perfect pairing on the reduced chart extends to every base change. The two admitted results
used here are `Isospectral.haiman2001_prop_3_7_4_orderedChart_pairing` and
`Isospectral.haiman2001_theorem_1_orderedChart_flat`. -/
theorem familyPairing_surjective : Function.Surjective (familyPairing p h0) := by
  let D := ReducedChartRing μ
  let u := Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (ChartRing μ)).radical
  let v : D →ₐ[ℂ] R := Ideal.Quotient.liftₐ _ p (fun a ha => radical_le_ker p ha)
  have hv : v.comp u = p := Ideal.Quotient.liftₐ_comp _ _ _
  suffices Function.Surjective (familyPairing (v.comp u) h0) by rwa [hv] at this
  let : Algebra D R := v.toRingHom.toAlgebra
  let : IsScalarTower ℂ D R := IsScalarTower.of_algebraMap_eq' v.comp_algebraMap.symm
  let : IsNoetherianRing (ChartRing μ) := Algebra.FiniteType.isNoetherianRing ℂ _
  let : IsNoetherianRing D := inferInstanceAs (IsNoetherianRing (ReducedChartRing μ))
  let M := MvPolynomial (Cell μ × Fin 2) D ⧸ orderedSpectrumFibreIdeal μ (Cell μ) u
  let : Nonempty (Cell μ) := ⟨⟨_, h0⟩⟩
  let : Module.Finite D M := orderedSpectrumFibre_finite (ι := Cell μ) u
  let : Module.Flat D M := orderedSpectrumFibre_flat u (by simp [Cell, YoungDiagram.size])
  let := Module.finitePresentation_of_finite D M
  let : Module.Projective D M := Module.Flat.projective_of_finitePresentation
  let hj := isBaseChange_polynomialQuotientSpecialize
    (R := D) (S := R) (map_orderedSpectrumFibreIdeal (ι := Cell μ) u v)
  refine pairing_surjective_of_baseChange hj (orderedAlternantPairing u h0)
    (familyPairing (v.comp u) h0)
    (haiman2001_prop_3_7_4_orderedChart_pairing μ h0).surjective ?_
  intro x y
  let j := polynomialQuotientSpecialize (R := D) (S := R)
    (map_orderedSpectrumFibreIdeal (ι := Cell μ) u v)
  change familyAlternant (v.comp u) h0 (j x * j y) = algebraMap D R (orderedAlternant u h0 (x * y))
  rw [← map_mul j]
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (x * y)
  rw [← hf]
  exact (map_orderedAlternatingCoefficient (algebraMap D R) (chartHomEquiv μ u).2 h0 f).symm

end Families

section Relations

variable {μ ν lam : YoungDiagram} {R : Type} [CommRing R] [Algebra ℂ R]
  (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
  (hμ : (0, 0) ∈ μ.cells) (hν : (0, 0) ∈ ν.cells)
local notation "D" => MvPolynomial ((Cell μ ⊕ Cell ν) × Fin 2) R
local notation "I" => orderedSpectrumFibreIdeal lam (Cell μ ⊕ Cell ν) p
local notation "J" => orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) p₁ p₂
local notation "Q" => (D ⧸ J)

/-- Apply the alternation of the first input to the first block of labels and the alternation of the
second input to the second block, and multiply the two values. -/
def inputAlternant : Module.Dual R Q :=
  (productFunctional (familyAlternant p₁ hμ) (familyAlternant p₂ hν)).comp
    (orderedSpectrumFibreProductQuotientEquiv p₁ p₂).toLinearMap

/-- The ideal generated by the values of `inputAlternant` on the relations of the ordered output. -/
def alternantIdeal : Ideal R :=
  Ideal.span {r | ∃ f ∈ I, inputAlternant p₁ p₂ hμ hν (Ideal.Quotient.mk J f) = r}

/-- Over a local algebra, every linear functional on the product of the two ordered input algebras
is multiplication by an element followed by `inputAlternant`. -/
theorem inputAlternant_surjective [IsLocalRing R] (l : Module.Dual R Q) :
    ∃ x, ∀ y, l y = inputAlternant p₁ p₂ hμ hν (x * y) := by
  let : Nonempty (Cell μ) := ⟨⟨_, hμ⟩⟩
  let := orderedSpectrumFibre_finite (ι := Cell μ) p₁
  let := orderedSpectrumFibre_flat (ι := Cell μ) p₁ (by simp [Cell, YoungDiagram.size])
  let := Module.free_of_flat_of_isLocalRing (R := R)
    (P := MvPolynomial (Cell μ × Fin 2) R ⧸ orderedSpectrumFibreIdeal μ (Cell μ) p₁)
  let E := orderedSpectrumFibreProductQuotientEquiv (ι := Cell μ) (κ := Cell ν) p₁ p₂
  obtain ⟨x, hx⟩ := productFunctional_surjective
    (familyAlternant p₁ hμ) (familyAlternant p₂ hν) (familyPairing p₁ hμ) (familyPairing p₂ hν)
    (fun _ _ => rfl) (fun _ _ => rfl) (familyPairing_surjective p₁ hμ)
    (familyPairing_surjective p₂ hν) (l.comp E.symm.toLinearMap)
  refine ⟨E.symm x, fun y => ?_⟩
  change l y = productFunctional _ _ (E (E.symm x * y))
  rw [map_mul E, E.apply_symm_apply]
  simpa only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, E.symm_apply_apply] using hx (E y)

/-- The values of the one functional `inputAlternant` on the relations of the output generate the
ideal `orderedContainmentIdeal`, whose definition uses all linear functionals. Indeed any functional
applied to a relation equals `inputAlternant` applied to a multiple of that relation, and the
multiple is again a relation. -/
theorem alternantIdeal_eq_orderedContainmentIdeal [IsLocalRing R] :
    alternantIdeal p p₁ p₂ hμ hν =
      orderedContainmentIdeal (ι := Cell μ) (κ := Cell ν) p p₁ p₂ := by
  apply congrArg Ideal.span
  ext r
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, inputAlternant p₁ p₂ hμ hν, rfl⟩
  · rintro ⟨f, hf, l, rfl⟩
    obtain ⟨x, hx⟩ := inputAlternant_surjective p₁ p₂ hμ hν l
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨g * f, (I).mul_mem_left g hf, ?_⟩
    rw [map_mul, ← hx]

end Relations

section Union

variable {μ ν lam : YoungDiagram} {R : Type} [CommRing R] [Algebra ℂ R] [IsLocalRing R]
  (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
  (e : Cell lam ≃ Cell μ ⊕ Cell ν) (i : Cell μ) (j : Cell ν)

local notation "A" => TripleChartRing μ ν lam
local notation "Y" => Cell μ ⊕ Cell ν
local notation "π" => tripleChartCoordinateMap μ ν lam
local notation "out" => tripleChartOutput μ ν lam
local notation "left" => tripleChartFirst μ ν lam
local notation "right" => tripleChartSecond μ ν lam
local notation "coords" => (aeval (tripleFamilyCoordinates p p₁ p₂) :
  MvPolynomial (TVar μ ν lam) ℂ →ₐ[ℂ] R)

include e i j in
/-- Over a local complex algebra, `orderedContainmentIdeal` is the ideal generated by the equations
of the union at the triple `(p₁, p₂, p)`. By `orderedContainmentIdeal_eq_union` this holds on a
principal open set of the triple chart where the ordered algebras are free. The closed point of the
local algebra selects such an open set. Comparing the two ideals modulo every ideal of the local
algebra gives the equality. -/
theorem orderedContainmentIdeal_eq_map_unionIdeal :
    orderedContainmentIdeal (ι := Cell μ) (κ := Cell ν) p p₁ p₂ =
      (unionIdeal μ ν lam).map (coords).toRingHom := by
  let a := tripleChartEvaluation p p₁ p₂
  let q := Ideal.comap a.toRingHom (IsLocalRing.maximalIdeal R)
  have : q.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨f, hf, ho, hi⟩ := exists_ordered_free_open q e i j
  let S := Localization.Away f
  let u := IsScalarTower.toAlgHom ℂ A S
  let := tripleChartRing_finiteType μ ν lam
  let : Algebra.FinitePresentation A S := IsLocalization.Away.finitePresentation f
  let : Algebra.FiniteType ℂ S := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let := regular_tripleChart_localization (S := S) (.powers f)
  have hu : IsUnit (a f) := IsLocalRing.notMem_maximalIdeal.mp hf
  let v : S →ₐ[ℂ] R := IsLocalization.Away.liftAlgHom f (f := a) hu
  have hv : v.comp u = a := AlgHom.ext fun x => IsLocalization.Away.lift_eq f (S := S) hu x
  obtain ⟨h₁,h₂,h₃⟩ := tripleChartEvaluation_factors p p₁ p₂
  have hc : a.comp π = coords := by
    rw [comp_tripleChartCoordinateMap, show a.comp out = p from h₃,
      show a.comp left = p₁ from h₁, show a.comp right = p₂ from h₂]
  let : Nonempty (Cell μ) := ⟨i⟩
  let : Nonempty (Cell ν) := ⟨j⟩
  let := orderedSpectrumFibreProduct_finite (ι := Cell μ) (κ := Cell ν) p₁ p₂
  let := orderedSpectrumFibreProduct_flat (ι := Cell μ) (κ := Cell ν) p₁ p₂
    (by simp [Cell, YoungDiagram.size]) (by simp [Cell, YoungDiagram.size])
  let : Module.Free R (MvPolynomial ((Y) × Fin 2) R ⧸
      orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) p₁ p₂) :=
    Module.free_of_flat_of_isLocalRing
  have test (K : Ideal R) :
      orderedContainmentIdeal (ι := Cell μ) (κ := Cell ν) p p₁ p₂ ≤ K ↔
        (unionIdeal μ ν lam).map (coords).toRingHom ≤ K := by
    let z := Ideal.Quotient.mkₐ ℂ K
    have hk : RingHom.ker z.toRingHom = K := Ideal.mk_ker
    have h := orderedContainmentIdeal_le_ker_iff (ι := Cell μ) (κ := Cell ν)
      (u.comp out) (u.comp left) (u.comp right) (z.comp v)
    rw [orderedContainmentIdeal_eq_union (S := S) f e i j, ← Ideal.map_eq_bot_iff_le_ker,
      Ideal.map_map] at h
    change (unionIdeal μ ν lam).map ((z.comp v).comp (u.comp π)).toRingHom = ⊥ ↔ _ at h
    have comp {D : Type} [CommRing D] [Algebra ℂ D] (w : D →ₐ[ℂ] A) :
        (z.comp v).comp (u.comp w) = z.comp (a.comp w) := by rw [AlgHom.comp_assoc, ← AlgHom.comp_assoc v, hv]
    rw [comp, hc, comp, comp, comp, show a.comp out = p from h₃,
      show a.comp left = p₁ from h₁, show a.comp right = p₂ from h₂] at h
    rw [← hk, orderedContainmentIdeal_le_ker_iff, ← Ideal.map_eq_bot_iff_le_ker,
      Ideal.map_map]
    exact h.symm
  exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)

/-- For two nonempty inputs whose sizes add up to that of the output, the values of `inputAlternant`
on the relations of the output generate the ideal of the equations of the union at the triple. This
holds over every local complex algebra, including algebras with nilpotent elements. -/
theorem alternantIdeal_eq_union (hμ : (0, 0) ∈ μ.cells) (hν : (0, 0) ∈ ν.cells)
    (split : Cell lam ≃ Cell μ ⊕ Cell ν) :
    alternantIdeal p p₁ p₂ hμ hν = (unionIdeal μ ν lam).map (coords).toRingHom := by
  rw [alternantIdeal_eq_orderedContainmentIdeal]
  exact orderedContainmentIdeal_eq_map_unionIdeal p p₁ p₂ split ⟨_, hμ⟩ ⟨_, hν⟩

/-- A triple of chart points lies on the union correspondence if and only if `inputAlternant`
vanishes on every relation of the ordered output. -/
theorem unionIdeal_le_ker_iff_inputAlternant (hμ : (0, 0) ∈ μ.cells) (hν : (0, 0) ∈ ν.cells)
    (split : Cell lam ≃ Cell μ ⊕ Cell ν) :
    unionIdeal μ ν lam ≤ RingHom.ker (coords).toRingHom ↔
      ∀ f ∈ orderedSpectrumFibreIdeal lam (Y) p, inputAlternant p₁ p₂ hμ hν
        (Ideal.Quotient.mk (orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) p₁ p₂) f) = 0 := by
  rw [← Ideal.map_eq_bot_iff_le_ker, ← alternantIdeal_eq_union p p₁ p₂ hμ hν split,
    alternantIdeal, eq_bot_iff, Ideal.span_le]
  constructor
  · exact fun h f hf => Ideal.mem_bot.mp (h ⟨f, hf, rfl⟩)
  · rintro h _ ⟨f, hf, rfl⟩
    exact Ideal.mem_bot.mpr (h f hf)

/-- The functional `inputAlternant` is defined on the ordered output: some linear functional on the
ordered output has the same values on all labelled polynomials. The definition does not assume that
the output ideal is contained in the input ideals. -/
def FactorsThroughOutput (hμ : (0, 0) ∈ μ.cells) (hν : (0, 0) ∈ ν.cells) : Prop :=
  ∃ l : Module.Dual R (MvPolynomial ((Y) × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam (Y) p),
    ∀ f, l (Ideal.Quotient.mk _ f) =
      inputAlternant p₁ p₂ hμ hν
        (Ideal.Quotient.mk (orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) p₁ p₂) f)

/-- A triple of chart points lies on the union correspondence if and only if `inputAlternant` is
defined on the ordered output. -/
theorem unionIdeal_le_ker_iff_factorsThroughOutput
    (hμ : (0, 0) ∈ μ.cells) (hν : (0, 0) ∈ ν.cells) (split : Cell lam ≃ Cell μ ⊕ Cell ν) :
    unionIdeal μ ν lam ≤ RingHom.ker (coords).toRingHom ↔
      FactorsThroughOutput p p₁ p₂ hμ hν := by
  rw [unionIdeal_le_ker_iff_inputAlternant p p₁ p₂ hμ hν split]
  constructor
  · intro h
    let I := orderedSpectrumFibreIdeal lam (Y) p
    let J := orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) p₁ p₂
    let l := (inputAlternant p₁ p₂ hμ hν).comp (Ideal.Quotient.mkₐ R J).toLinearMap
    exact ⟨(I.restrictScalars R).liftQ l (fun f hf => h f hf), fun _ => rfl⟩
  · rintro ⟨l, hl⟩ f hf
    rw [← hl, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]

/-- For positive ranks, the pair `(P, Q)` comes from the union correspondence if and only if there
are input chart points that represent the two quotients and for which `inputAlternant` is defined on
the ordered output. The proof does not use the rank of `Γ`. -/
theorem hasUnionInputs_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (split : Cell lam ≃ Fin a ⊕ Fin b)
    (P : Matrix (Fin a) (Cell lam) R) (Q : Matrix (Fin b) (Cell lam) R) :
    HasUnionInputs p P Q ↔
      ∃ (α β : YoungDiagram) (u : ChartRing α →ₐ[ℂ] R) (v : ChartRing β →ₐ[ℂ] R)
        (hα : (0, 0) ∈ α.cells) (hβ : (0, 0) ∈ β.cells),
        α.size = a ∧ β.size = b ∧ MatchesQuotient p P u ∧ MatchesQuotient p Q v ∧
        FactorsThroughOutput p u v hα hβ := by
  have origin (α : YoungDiagram) (h : 0 < α.size) : (0, 0) ∈ α.cells := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp h
    exact α.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hx
  have labels (α β : YoungDiagram) (h : α.size = a) (k : β.size = b) :
      Nonempty (Cell lam ≃ Cell α ⊕ Cell β) := by
    rw [← Fintype.card_eq, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    exact (nonempty_blockEquiv_iff.mp ⟨split⟩).trans (congrArg₂ Nat.add h k).symm
  constructor
  · rintro ⟨α, β, u, v, h, k, hu, hv, ht⟩
    have hα := origin α (h.symm ▸ ha)
    have hβ := origin β (k.symm ▸ hb)
    obtain ⟨w⟩ := labels α β h k
    exact ⟨α, β, u, v, hα, hβ, h, k, hu, hv,
      (unionIdeal_le_ker_iff_factorsThroughOutput p u v hα hβ w).mp ht⟩
  · rintro ⟨α, β, u, v, hα, hβ, h, k, hu, hv, ht⟩
    obtain ⟨w⟩ := labels α β h k
    exact ⟨α, β, u, v, h, k, hu, hv,
      (unionIdeal_le_ker_iff_factorsThroughOutput p u v hα hβ w).mpr ht⟩

end Union

end
end UnionCorr.Plucker
