import StanleyConj.UnionFibreKoszulInvariants
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import Mathlib.RingTheory.LocalRing.Module

/-!
# Base change on the triple chart for the restriction kernel

On an affine base the two coefficient algebras of the coordinate Koszul complex are
polynomial quotients. Extending their defining ideals to a new base computes the tensor
products even for a nonflat specialization, such as evaluation at a collision. The
reduction defining the isospectral scheme takes place before this pullback, as in
[Haiman, Definition 3.2.4](https://arxiv.org/pdf/math/0010246v2#page=9).

For the label counts prescribed by the colengths, Haiman identifies the isospectral
family with the universal family of symmetric-group clusters and obtains a locally free
Procesi algebra of rank `n!`. The Hom and trace comparisons below take the relevant
freeness on a chosen open as a hypothesis. See [Haiman, Theorem 6](https://arxiv.org/pdf/math/0010246v2#page=57).
-/

open MvPolynomial Algebra.TensorProduct CategoryTheory
open scoped TensorProduct

namespace UnionCorr.Isospectral

noncomputable section

section Quotient

variable {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Specializing the coefficients in a polynomial quotient sends each variable to
the same variable over the new base. The target ideal is the extended source ideal. -/
def polynomialQuotientSpecialize {I : Ideal (MvPolynomial σ R)}
    {J : Ideal (MvPolynomial σ S)} (h : I.map (MvPolynomial.map (algebraMap R S)) = J) :
    (MvPolynomial σ R ⧸ I) →ₐ[R] (MvPolynomial σ S ⧸ J) :=
  Ideal.quotientMapₐ J (mapAlgHom (Algebra.ofId R S)) (h ▸ Ideal.le_comap_map)

/-- The tensor product of a polynomial quotient with a new coefficient ring is the
quotient by the extended ideal. This identification needs no flatness hypothesis. -/
def polynomialQuotientBaseChange {I : Ideal (MvPolynomial σ R)}
    {J : Ideal (MvPolynomial σ S)} (h : I.map (MvPolynomial.map (algebraMap R S)) = J) :
    S ⊗[R] (MvPolynomial σ R ⧸ I) ≃ₐ[S] (MvPolynomial σ S ⧸ J) := by
  let P := MvPolynomial σ R
  let e := algebraTensorAlgEquiv (σ := σ) R S
  refine (tensorQuotientEquiv (R := R) S P S I).trans (Ideal.quotientEquivAlg _ J e ?_)
  change J = (I.map (includeRight (R := R) (A := S) (B := P)).toRingHom).map e.toRingHom
  rw [Ideal.map_map]
  have he : e.toRingHom.comp (includeRight (R := R) (A := S) (B := P)).toRingHom =
      MvPolynomial.map (algebraMap R S) := by
    apply RingHom.ext
    intro f
    change e (1 ⊗ₜ[R] f) = _
    simp [e]
  rw [he, h]

/-- Under the tensor-product identification, a pure tensor maps to a scalar times
the specialized polynomial class. In particular, unit tensors give the canonical
map used to specialize coordinate multiplication and Hom. -/
theorem polynomialQuotientBaseChange_tmul {I : Ideal (MvPolynomial σ R)}
    {J : Ideal (MvPolynomial σ S)} (h : I.map (MvPolynomial.map (algebraMap R S)) = J)
    (s : S) (x : MvPolynomial σ R ⧸ I) :
    polynomialQuotientBaseChange h (s ⊗ₜ[R] x) = s • polynomialQuotientSpecialize h x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk J (algebraTensorAlgEquiv R S (s ⊗ₜ[R] f)) =
    s • Ideal.Quotient.mk J (MvPolynomial.map (algebraMap R S) f)
  rw [algebraTensorAlgEquiv_tmul]
  exact (Ideal.Quotient.mkₐ S J).toLinearMap.map_smul s _

/-- The polynomial specialization map exhibits the target module as scalar extension,
with compatibility on representatives supplied by the pure tensor formula. -/
theorem isBaseChange_polynomialQuotientSpecialize {I : Ideal (MvPolynomial σ R)}
    {J : Ideal (MvPolynomial σ S)} (h : I.map (MvPolynomial.map (algebraMap R S)) = J) :
    IsBaseChange S (polynomialQuotientSpecialize h).toLinearMap :=
  IsBaseChange.of_equiv (polynomialQuotientBaseChange h).toLinearEquiv fun x =>
    (polynomialQuotientBaseChange_tmul h 1 x).trans (one_smul _ _)

end Quotient

section Trace

variable {R S B C : Type*} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
variable [Algebra R S] [Algebra R B] [Algebra R C] [Algebra S C] [IsScalarTower R S C]

/-- Multiplication trace on a finite free algebra commutes with arbitrary scalar
extension. A basis for the source algebra specializes to a basis for the target,
and the diagonal entries of its multiplication matrix specialize individually.
See the trace construction in the [Stacks Project, Tag 0BVH](https://stacks.math.columbia.edu/tag/0BVH). -/
theorem algebraTrace_specialize [Module.Free R B] [Module.Finite R B] (β : B →ₐ[R] C)
    (h : IsBaseChange S β.toLinearMap) (x : B) :
    Algebra.trace S C (β x) = algebraMap R S (Algebra.trace R B x) := by
  classical
  let b := Module.Free.chooseBasis R B
  have hm : h.endHom (Algebra.lmul R B x) = Algebra.lmul S C (β x) := by
    apply h.algHom_ext
    intro y
    exact (h.endHom_comp_apply (Algebra.lmul R B x) y).trans (map_mul β x y)
  rw [Algebra.trace_apply, Algebra.trace_apply, ← hm, LinearMap.trace_eq_matrix_trace S (h.basis b),
    LinearMap.trace_eq_matrix_trace R b, IsBaseChange.endHom_toMatrix]
  simp [Matrix.trace, Matrix.diag, map_sum]

end Trace

variable {μ ν lam : YoungDiagram} {ι κ R S : Type*} [Fintype ι] [Fintype κ]
variable [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- Pulling back an ordered family along two successive chart maps agrees with pulling
it back along their composite. No second radical is taken on the new base. -/
theorem map_orderedSpectrumFibreIdeal (p : ChartRing μ →ₐ[ℂ] R) (g : R →ₐ[ℂ] S) :
    (orderedSpectrumFibreIdeal μ ι p).map (MvPolynomial.map g.toRingHom) =
      orderedSpectrumFibreIdeal μ ι (g.comp p) := by
  change (((orderedChartSpectrumIdeal μ ι).radical.map (MvPolynomial.map p.toRingHom)).map
    (MvPolynomial.map g.toRingHom)) = (orderedChartSpectrumIdeal μ ι).radical.map
      (MvPolynomial.map (g.comp p).toRingHom)
  rw [Ideal.map_map]
  congr 1
  exact RingHom.ext (MvPolynomial.map_map _ _)

omit [Algebra ℂ R] [Algebra ℂ S] in
/-- Extending a polynomial ideal along a relabelling commutes with extending its
coefficients. This applies separately to the inclusions of the two label blocks. -/
private theorem map_rename_ideal_coefficients {α β : Type*} (j : α → β)
    (I : Ideal (MvPolynomial α R)) (g : R →+* S) :
    (I.map (rename j)).map (MvPolynomial.map g) = (I.map (MvPolynomial.map g)).map (rename j) := by
  change (I.map (rename j).toRingHom).map _ = (I.map _).map (rename j).toRingHom
  rw [Ideal.map_map, Ideal.map_map, MvPolynomial.map_comp_rename]

/-- Extending coefficients in the product of the two ordered families preserves both
blocks of its defining relations, including along nonflat base changes. -/
theorem map_orderedSpectrumFibreProductIdeal (p₁ : ChartRing μ →ₐ[ℂ] R)
    (p₂ : ChartRing ν →ₐ[ℂ] R) (g : R →ₐ[ℂ] S) :
    (orderedSpectrumFibreProductIdeal ι κ p₁ p₂).map (MvPolynomial.map g.toRingHom) =
      orderedSpectrumFibreProductIdeal ι κ (g.comp p₁) (g.comp p₂) := by
  unfold orderedSpectrumFibreProductIdeal
  rw [Ideal.map_sup, ← map_orderedSpectrumFibreIdeal, ← map_orderedSpectrumFibreIdeal]
  rw [map_rename_ideal_coefficients, map_rename_ideal_coefficients]

section BaseChange

variable [Algebra R S] [IsScalarTower ℂ R S]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)

local notation "g" => IsScalarTower.toAlgHom ℂ R S

/-- The output algebra on the new base is obtained by tensoring the original ordered
output algebra. Its unit and its ordered coordinates specialize as polynomial classes. -/
def orderedOutputBaseChange :
    S ⊗[R] (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p) ≃ₐ[S]
      (MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) (AlgHom.comp g p)) :=
  polynomialQuotientBaseChange (map_orderedSpectrumFibreIdeal p g)

/-- The analogous base-change isomorphism for the product of the two input algebras,
with their coordinates placed in the same ambient labelled plane as the output. -/
def orderedInputProductBaseChange :
    S ⊗[R] (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂) ≃ₐ[S]
      (MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸ orderedSpectrumFibreProductIdeal ι κ (AlgHom.comp g p₁) (AlgHom.comp g p₂)) :=
  polynomialQuotientBaseChange (map_orderedSpectrumFibreProductIdeal p₁ p₂ g)

local notation "M" => (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)
local notation "N" => (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)
local notation "Mₛ" => (MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) (AlgHom.comp g p))
local notation "Nₛ" => (MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸
  orderedSpectrumFibreProductIdeal ι κ (AlgHom.comp g p₁) (AlgHom.comp g p₂))

/-- Extend a base-linear map between the two ordered algebras to the new base.
Both its domain and codomain change. On polynomial classes it applies the original
map first and then specializes its value on the target. -/
def orderedHomSpecialize : (M →ₗ[R] N) →ₗ[R] (Mₛ →ₗ[S] Nₛ) :=
  (isBaseChange_polynomialQuotientSpecialize (map_orderedSpectrumFibreIdeal p g)).linearMapLeftRightHom
    (polynomialQuotientSpecialize (map_orderedSpectrumFibreProductIdeal p₁ p₂ g)).toLinearMap

/-- On a free chart for the output family, the full module of base-linear maps
commutes with arbitrary base change. Finiteness of the output is proved on every chart.
The remaining freeness input is the local assertion supplied geometrically by Haiman. -/
theorem isBaseChange_orderedHomSpecialize [Module.Free R M] :
    IsBaseChange S (orderedHomSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂) := by
  let := orderedSpectrumFibre_finite (ι := ι ⊕ κ) p
  exact (isBaseChange_polynomialQuotientSpecialize (map_orderedSpectrumFibreIdeal p g)).linearMapLeftRight
    (isBaseChange_polynomialQuotientSpecialize (map_orderedSpectrumFibreProductIdeal p₁ p₂ g))

/-- Evaluating a specialized Hom on a specialized source element specializes the
original value. In particular this holds at the unit, which fixes the trace normalization. -/
theorem orderedHomSpecialize_apply (φ : M →ₗ[R] N) (x : M) :
    orderedHomSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ φ
        (polynomialQuotientSpecialize (map_orderedSpectrumFibreIdeal p g) x) =
      polynomialQuotientSpecialize (map_orderedSpectrumFibreProductIdeal p₁ p₂ g) (φ x) :=
  IsBaseChange.linearMapLeftRightHom_comp_apply _ _ _ _

/-- For a coordinate direction the specialized commutator equals the commutator of
the specialized map. Thus the first Koszul differential over the chart specializes
to the differential on the new family, including on closed fibres. -/
theorem orderedHomSpecialize_coordinate (φ : M →ₗ[R] N) (i : (ι ⊕ κ) × Fin 2) :
    orderedHomSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ (coordinateKoszulD₀ M N φ i) =
      coordinateKoszulD₀ Mₛ Nₛ (orderedHomSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ φ) i := by
  let hM := map_orderedSpectrumFibreIdeal (ι := ι ⊕ κ) p g
  let hN := map_orderedSpectrumFibreProductIdeal (ι := ι) (κ := κ) p₁ p₂ g
  let α := polynomialQuotientSpecialize hM
  let β := polynomialQuotientSpecialize hN
  let F := orderedHomSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂
  have hα (x : M) : α ((X i : MvPolynomial _ R) • x) = (X i : MvPolynomial _ S) • α x := by
    change α (Ideal.Quotient.mk _ (X i) * x) = Ideal.Quotient.mk _ (X i) * α x
    rw [map_mul]
    exact congrArg (· * α x) (congrArg (Ideal.Quotient.mk _) (map_X (algebraMap R S) i))
  have hβ (y : N) : β ((X i : MvPolynomial _ R) • y) = (X i : MvPolynomial _ S) • β y := by
    change β (Ideal.Quotient.mk _ (X i) * y) = Ideal.Quotient.mk _ (X i) * β y
    rw [map_mul]
    exact congrArg (· * β y) (congrArg (Ideal.Quotient.mk _) (map_X (algebraMap R S) i))
  apply (isBaseChange_polynomialQuotientSpecialize hM).algHom_ext
  intro x
  refine (orderedHomSpecialize_apply (ι := ι) (κ := κ) (S := S) p p₁ p₂ _ x).trans ?_
  change β ((X i : MvPolynomial _ R) • φ x - φ ((X i : MvPolynomial _ R) • x)) =
    (X i : MvPolynomial _ S) • F φ (α x) - F φ ((X i : MvPolynomial _ S) • α x)
  rw [map_sub, hβ, ← hα]
  exact congrArg₂ (· - ·) (congrArg ((X i : MvPolynomial _ S) • ·)
    (orderedHomSpecialize_apply (ι := ι) (κ := κ) (S := S) p p₁ p₂ φ x).symm) (orderedHomSpecialize_apply (ι := ι) (κ := κ) (S := S) p p₁ p₂ φ _).symm

/-- Specialization commutes with permutations of all output labels. Both operations
on the ordered algebra are induced by coefficient change and renaming on polynomials. -/
theorem orderedOutputSpecialize_relabel (e : Equiv.Perm (ι ⊕ κ)) (x : M) :
    polynomialQuotientSpecialize (map_orderedSpectrumFibreIdeal p g) (orderedSpectrumFibreRelabel e p x) =
      orderedSpectrumFibreRelabel e ((g).comp p)
        (polynomialQuotientSpecialize (map_orderedSpectrumFibreIdeal p g) x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [orderedSpectrumFibreRelabel_mk]
  exact congrArg (Ideal.Quotient.mk _) (map_rename (algebraMap R S) (Prod.map e id) f)

/-- Specialization commutes with the two independent label permutations on the
product algebra. In the common ordered plane this follows on polynomial representatives. -/
theorem orderedInputProductSpecialize_relabel (e : Equiv.Perm ι × Equiv.Perm κ) (y : N) :
    polynomialQuotientSpecialize (map_orderedSpectrumFibreProductIdeal p₁ p₂ g)
        (orderedSpectrumFibreProductRelabel e p₁ p₂ y) =
      orderedSpectrumFibreProductRelabel e ((g).comp p₁) ((g).comp p₂)
        (polynomialQuotientSpecialize (map_orderedSpectrumFibreProductIdeal p₁ p₂ g) y) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [orderedSpectrumFibreProductRelabel_mk]
  change Ideal.Quotient.mk _ (MvPolynomial.map _ (rename _ f)) =
    orderedSpectrumFibreProductRelabel e _ _ (Ideal.Quotient.mk _ (MvPolynomial.map _ f))
  rw [orderedSpectrumFibreProductRelabel_mk, map_rename]

set_option maxHeartbeats 800000 in
/-- An equivariant zero-form specializes to an equivariant zero-form on the new
base. The assertion applies before imposing the coordinate commutator equations. -/
def orderedInvariantZeroSpecialize :
    orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 0 →ₛₗ[algebraMap R S]
      orderedFibreInvariantCochains (ι := ι) (κ := κ) ((g).comp p) ((g).comp p₁) ((g).comp p₂) 0 := by
  let F := orderedHomSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂
  let hM := map_orderedSpectrumFibreIdeal (ι := ι ⊕ κ) p g
  let α := polynomialQuotientSpecialize hM
  let β := polynomialQuotientSpecialize (map_orderedSpectrumFibreProductIdeal (ι := ι) (κ := κ) p₁ p₂ g)
  refine {
    toFun := fun a => ⟨AlternatingMap.constOfIsEmpty _ _ _ (F (a.val 0)), ?_⟩
    map_add' := fun a b => ?_
    map_smul' := fun c a => ?_ }
  · intro e v x
    let u := orderedSpectrumFibreRelabel (e.1.sumCongr e.2) ((g).comp p)
    let w := orderedSpectrumFibreProductRelabel e ((g).comp p₁) ((g).comp p₂)
    let φ := a.val 0
    have he : (F φ).comp u.toLinearMap = w.toLinearMap.comp (F φ) := by
      apply (isBaseChange_polynomialQuotientSpecialize hM).algHom_ext
      intro y
      change F φ (u (α y)) = w (F φ (α y))
      have hf (z : M) : F φ (α z) = β (φ z) :=
        orderedHomSpecialize_apply (ι := ι) (κ := κ) (S := S) p p₁ p₂ φ z
      have hu := orderedOutputSpecialize_relabel (ι := ι) (κ := κ) (S := S) p (e.1.sumCongr e.2) y
      have hw := orderedInputProductSpecialize_relabel (S := S) p₁ p₂ e (φ y)
      change α _ = u (α y) at hu
      rw [← hu, hf, hf, ← hw]
      exact congrArg β (a.property e 0 y)
    exact LinearMap.congr_fun he x
  · exact Subtype.ext (AlternatingMap.ext fun _ => F.map_add (a.val 0) (b.val 0))
  · apply Subtype.ext
    apply AlternatingMap.ext
    intro v
    change F (c • a.val 0) = algebraMap R S c • F (a.val 0)
    rw [F.map_smul, IsScalarTower.algebraMap_smul]

/-- Multiplication trace of the image of the output unit, divided by the prescribed
rank of the product algebra. Using a fixed rank makes the same normalization available
on every base of a constant-rank free chart. -/
def orderedFamilyTraceAtOne (d : ℕ) : Module.Dual R (M →ₗ[R] N) :=
  algebraMap ℂ R (d : ℂ)⁻¹ • ((Algebra.trace R N).comp (LinearMap.applyₗ 1))

/-- On a free chart for the two-input product, the normalized trace of a specialized
Hom is the scalar extension of its original value. This holds for every fixed rank
parameter and every specialization of the base, including a closed point. -/
theorem orderedFamilyTraceAtOne_specialize [Module.Free R N] (d : ℕ) (φ : M →ₗ[R] N) :
    orderedFamilyTraceAtOne (ι := ι) (κ := κ) ((g).comp p) ((g).comp p₁) ((g).comp p₂) d
        (orderedHomSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ φ) =
      algebraMap R S (orderedFamilyTraceAtOne (ι := ι) (κ := κ) p p₁ p₂ d φ) := by
  let hM := map_orderedSpectrumFibreIdeal (ι := ι ⊕ κ) p g
  let hN := map_orderedSpectrumFibreProductIdeal (ι := ι) (κ := κ) p₁ p₂ g
  let β := polynomialQuotientSpecialize hN
  let F := orderedHomSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂
  have h₁ : F φ 1 = β (φ 1) := by
    simpa only [map_one] using orderedHomSpecialize_apply (ι := ι) (κ := κ) (S := S) p p₁ p₂ φ 1
  let := orderedSpectrumFibreProduct_finite (ι := ι) (κ := κ) p₁ p₂
  change algebraMap ℂ S _ * Algebra.trace S Nₛ (F φ 1) =
    algebraMap R S (algebraMap ℂ R _ * Algebra.trace R N (φ 1))
  rw [h₁, algebraTrace_specialize β (isBaseChange_polynomialQuotientSpecialize hN),
    map_mul, ← IsScalarTower.algebraMap_apply]

/-- The normalized trace functional on invariant zero-forms of the relative Koszul
complex. It evaluates the underlying Hom on the unit of the ordered output algebra. -/
def orderedFamilyTraceZeroCochain (d : ℕ) :
    Module.Dual R (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 0) where
  toFun a := orderedFamilyTraceAtOne (ι := ι) (κ := κ) p p₁ p₂ d (a.val 0)
  map_add' a b := (orderedFamilyTraceAtOne (ι := ι) (κ := κ) p p₁ p₂ d).map_add (a.val 0) (b.val 0)
  map_smul' c a := (orderedFamilyTraceAtOne (ι := ι) (κ := κ) p p₁ p₂ d).map_smul c (a.val 0)

/-- The relative trace representative on invariant zero-forms commutes with
restriction to another affine base whenever the input product algebra is free
on the source chart. In particular its values can be computed before specialization. -/
theorem orderedFamilyTraceZeroCochain_specialize [Module.Free R N] (d : ℕ)
    (a : orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 0) :
    orderedFamilyTraceZeroCochain (ι := ι) (κ := κ) ((g).comp p) ((g).comp p₁) ((g).comp p₂) d
        (orderedInvariantZeroSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ a) =
      algebraMap R S (orderedFamilyTraceZeroCochain (ι := ι) (κ := κ) p p₁ p₂ d a) :=
  orderedFamilyTraceAtOne_specialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ d (a.val 0)

/-- The class of normalized trace in zeroth homology of the dual complex on an
affine family. The homology projection quotients the relative functional by the
image of the dual of the first coordinate differential. -/
def orderedFamilyTraceClass (d : ℕ) :
    (orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).homology 0 :=
  let L := orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
  (L.pOpcycles 0 ≫ L.isoHomologyι₀.inv) (orderedFamilyTraceZeroCochain (ι := ι) (κ := κ) p p₁ p₂ d)

/-- On a containment family with a free input product algebra of positive rank,
the relative trace class pairs to one with restriction of functions. The identity
holds in the base ring itself. It detects the class even over a nonreduced base. -/
theorem orderedFamilyTraceClass_restriction [Nontrivial R] [Module.Free R N]
    (hd : 0 < Module.finrank R N)
    (h : orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂) :
    orderedFamilyDualH0Evaluate p p₁ p₂ (orderedFibreRestriction p p₁ p₂ h)
        (orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ (Module.finrank R N)) = 1 := by
  unfold orderedFamilyTraceClass
  rw [orderedFamilyDualH0Evaluate_projection]
  have hdim : (Module.finrank R N : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  change algebraMap ℂ R (Module.finrank R N : ℂ)⁻¹ * Algebra.trace R N 1 = 1
  have h₁ := Algebra.trace_algebraMap (R := R) (S := N) (1 : R)
  rw [map_one, nsmul_eq_mul, mul_one] at h₁
  rw [h₁, ← map_natCast (algebraMap ℂ R), ← map_mul, inv_mul_cancel₀ hdim, map_one]

/-- On a positive-rank free containment family, the normalized trace class generates
a split copy of the base ring in degree-zero dual homology. Evaluation on restriction
is a left inverse to scalar multiplication of this class. -/
theorem orderedFamilyTraceClass_split [Nontrivial R] [Module.Free R N]
    (hd : 0 < Module.finrank R N)
    (h : orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂) :
    Function.LeftInverse (orderedFamilyDualH0Evaluate p p₁ p₂ (orderedFibreRestriction p p₁ p₂ h))
      (fun r : R => r • orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ (Module.finrank R N)) := by
  intro r
  rw [map_smul, orderedFamilyTraceClass_restriction p p₁ p₂ hd h, smul_eq_mul, mul_one]

/-- Nakayama's lemma for the relative trace class. On a Noetherian local chart,
if its image spans the residue-field tensor product of zeroth homology, the class
generates zeroth homology over the local ring. This applies to ambient local rings
at incidence points without requiring the two families to satisfy containment there.
See the [Stacks Project, Tag 00DV](https://stacks.math.columbia.edu/tag/00DV). -/
theorem orderedFamilyTraceClass_spans_of_residue [IsLocalRing R] [IsNoetherianRing R] (d : ℕ)
    (h : let H := (orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).homology 0
         let t := orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ d
         Submodule.span (IsLocalRing.ResidueField R)
           ({(1 : IsLocalRing.ResidueField R) ⊗ₜ[R] t} : Set (IsLocalRing.ResidueField R ⊗[R] H)) = ⊤) :
    ∀ z, ∃ r : R, r • orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ d = z := by
  let k := IsLocalRing.ResidueField R
  let t := orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ d
  let := finite_orderedFamilyDualH0 (ι := ι) (κ := κ) p p₁ p₂
  apply (Submodule.span_singleton_eq_top_iff R t).mp
  apply IsLocalRing.map_tensorProduct_mk_eq_top.mp
  rw [Submodule.map_span, Set.image_singleton, ← Submodule.restrictScalars_span R k
    Ideal.Quotient.mk_surjective, Submodule.restrictScalars_eq_top_iff]
  exact h

/-- On a Noetherian local containment family with a free input product of positive
rank, a one-dimensional residue-field tensor product of zeroth homology suffices
for the trace class to be a basis. Evaluation on restriction detects its nonzero
residue, and Nakayama gives generation over the local base. -/
theorem orderedFamilyTraceClass_bijective_of_residue_finrank_one
    [IsLocalRing R] [IsNoetherianRing R] [Module.Free R N] (hd : 0 < Module.finrank R N)
    (h : orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)
    (h₁ : let H := (orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).homology 0
          Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] H) = 1) :
    Function.Bijective (fun r : R => r • orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ (Module.finrank R N)) := by
  let k := IsLocalRing.ResidueField R
  let t := orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ (Module.finrank R N)
  let ε := orderedFamilyDualH0Evaluate p p₁ p₂ (orderedFibreRestriction p p₁ p₂ h)
  have hε : ε t = 1 := orderedFamilyTraceClass_restriction p p₁ p₂ hd h
  have hn : (1 : k) ⊗ₜ[R] t ≠ 0 := by
    intro hz
    have he := congrArg ((TensorProduct.AlgebraTensorModule.rid R k k).toLinearMap.comp
      (LinearMap.baseChange k ε)) hz
    apply one_ne_zero (α := k)
    simpa only [LinearMap.comp_apply, LinearMap.baseChange_tmul, hε, LinearEquiv.coe_coe,
      TensorProduct.AlgebraTensorModule.rid_tmul, one_smul, map_zero] using he
  refine ⟨(orderedFamilyTraceClass_split p p₁ p₂ hd h).injective, ?_⟩
  exact orderedFamilyTraceClass_spans_of_residue (ι := ι) (κ := κ) p p₁ p₂ _
    ((finrank_eq_one_iff_of_nonzero _ hn).mp h₁)

end BaseChange

/-- At a complex point, choosing the dimension of the product fibre for the rank
parameter recovers the trace representative that pairs to one with restriction
and spans the zeroth homology on the containment locus. -/
theorem orderedFamilyTraceZeroCochain_at_complex_point (p : ChartRing lam →ₐ[ℂ] ℂ)
    (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ) :
    orderedFamilyTraceZeroCochain (ι := ι) (κ := κ) p p₁ p₂
        (Module.finrank ℂ (OrderedBlockPlane ι κ ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)) =
      orderedFibreTraceZeroCochain (ι := ι) (κ := κ) p p₁ p₂ := rfl

/-- At a complex point of a free input-product chart, evaluating the actual
closed-fibre trace on a specialized invariant zero-form gives the specialized
value of the relative functional. Scalar extension of a basis identifies the
fibre dimension with the rank on the source chart. -/
theorem orderedFamilyTraceZeroCochain_closedPoint [Nontrivial R] [Algebra R ℂ] [IsScalarTower ℂ R ℂ]
    (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
    [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)]
    (a : orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 0) :
    let f := IsScalarTower.toAlgHom ℂ R ℂ
    let B := MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂
    orderedFibreTraceZeroCochain (ι := ι) (κ := κ) (f.comp p) (f.comp p₁) (f.comp p₂)
        (orderedInvariantZeroSpecialize (ι := ι) (κ := κ) (S := ℂ) p p₁ p₂ a) =
      algebraMap R ℂ (orderedFamilyTraceZeroCochain (ι := ι) (κ := κ) p p₁ p₂ (Module.finrank R B) a) := by
  classical
  intro f B
  let C := OrderedBlockPlane ι κ ⧸ orderedSpectrumFibreProductIdeal ι κ (f.comp p₁) (f.comp p₂)
  let := orderedSpectrumFibreProduct_finite (ι := ι) (κ := κ) p₁ p₂
  let b := Module.finBasis R B
  let h := isBaseChange_polynomialQuotientSpecialize (map_orderedSpectrumFibreProductIdeal (ι := ι) (κ := κ) p₁ p₂ f)
  have hd : Module.finrank ℂ C = Module.finrank R B :=
    (Module.finrank_eq_card_basis (h.basis b)).trans (Module.finrank_eq_card_basis b).symm
  rw [← orderedFamilyTraceZeroCochain_at_complex_point]
  exact hd ▸ orderedFamilyTraceZeroCochain_specialize (ι := ι) (κ := κ) (S := ℂ) p p₁ p₂ (Module.finrank ℂ C) a

section TripleChart

set_option maxSynthPendingDepth 6

/-- Coordinate algebra of the triple of monomial-basis charts for the two inputs
and the output. Each ordered algebra over this ring is pulled back from its own factor. -/
abbrev TripleChartRing (μ ν lam : YoungDiagram) := PairChartRing μ ν ⊗[ℂ] ChartRing lam

set_option synthInstance.maxHeartbeats 60000 in
/-- The product of the three monomial-basis charts is of finite type over ℂ.
This holds for arbitrary lengths, before imposing the union equations.
It supplies Noetherianity both on principal opens and at the monomial point. -/
theorem tripleChartRing_finiteType (μ ν lam : YoungDiagram) :
    Algebra.FiniteType ℂ (TripleChartRing μ ν lam) := by
  let : Algebra.FiniteType ℂ (PairChartRing μ ν) :=
    Algebra.FiniteType.trans (S := ChartRing μ) inferInstance inferInstance
  exact Algebra.FiniteType.trans (S := PairChartRing μ ν) inferInstance inferInstance

/-- The chart map classifying the first input on the universal triple chart. -/
def tripleChartFirst (μ ν lam : YoungDiagram) : ChartRing μ →ₐ[ℂ] TripleChartRing μ ν lam :=
  (includeLeft : PairChartRing μ ν →ₐ[ℂ] TripleChartRing μ ν lam).comp includeLeft

/-- The chart map classifying the second input on the universal triple chart. -/
def tripleChartSecond (μ ν lam : YoungDiagram) : ChartRing ν →ₐ[ℂ] TripleChartRing μ ν lam :=
  (includeLeft : PairChartRing μ ν →ₐ[ℂ] TripleChartRing μ ν lam).comp includeRight

/-- The chart map classifying the ordered output on the universal triple chart. -/
def tripleChartOutput (μ ν lam : YoungDiagram) : ChartRing lam →ₐ[ℂ] TripleChartRing μ ν lam :=
  includeRight

/-- The point of the triple chart determined by two input families and one output
family over the same affine base. On pure tensors it multiplies their three values. -/
def tripleChartEvaluation (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R)
    (p₂ : ChartRing ν →ₐ[ℂ] R) : TripleChartRing μ ν lam →ₐ[ℂ] R :=
  Algebra.TensorProduct.lift (Algebra.TensorProduct.lift p₁ p₂ (fun _ _ => Commute.all _ _)) p
    (fun _ _ => Commute.all _ _)

/-- Restricting the universal triple along the evaluation map recovers all three
specified chart maps. This identifies the two coefficient algebras of the universal
complex after pullback by the polynomial-quotient base-change theorems above. -/
theorem tripleChartEvaluation_factors (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R)
    (p₂ : ChartRing ν →ₐ[ℂ] R) :
    let q := tripleChartEvaluation p p₁ p₂
    q.comp (tripleChartFirst μ ν lam) = p₁ ∧ q.comp (tripleChartSecond μ ν lam) = p₂ ∧
      q.comp (tripleChartOutput μ ν lam) = p := by
  dsimp only [tripleChartEvaluation, tripleChartFirst, tripleChartSecond, tripleChartOutput]
  rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, lift_comp_includeLeft, lift_comp_includeLeft,
    lift_comp_includeRight', lift_comp_includeRight']
  exact ⟨rfl, rfl, rfl⟩

/-- On a universal triple chart, the affine candidate for the restriction kernel is
the termwise dual of block-invariant coordinate Koszul cochains in the ordered
families. Its comparison with the derived McKay kernel is a further geometric step. -/
def tripleChartDualKoszulComplex (μ ν lam : YoungDiagram) (ι κ : Type*) [Fintype ι] [Fintype κ] :=
  orderedFibreDualKoszulComplex (ι := ι) (κ := κ) (tripleChartOutput μ ν lam)
    (tripleChartFirst μ ν lam) (tripleChartSecond μ ν lam)

end TripleChart

end
end UnionCorr.Isospectral
