import StanleyConj.UnionRelativeKernel
import StanleyConj.UnionKoszulBaseChange
import Mathlib.RepresentationTheory.Basic

/-!
# Permutation averaging on the affine restriction complex

The two input label groups act on the coordinate directions and on both ordered
coefficient algebras. Averaging the induced conjugation action on an alternating
cochain projects onto the invariant term of the restriction complex. The order of
the group is a unit on every complex chart, including nonreduced charts.
-/

open MvPolynomial
namespace UnionCorr.Isospectral
noncomputable section

section Representation

variable {R G V H : Type*} [CommRing R] [Group G]
variable [AddCommGroup V] [Module R V] [AddCommGroup H] [Module R H]

/-- The induced action on an alternating cochain acts on its value and pulls each
argument back by the inverse group element. It retains the exterior permutation signs. -/
def formRepresentation (D : Representation R G V) (T : Representation R G H) (n : ℕ) :
    Representation R G (V [⋀^Fin n]→ₗ[R] H) where
  toFun g := {
    toFun := fun a => (T g).compAlternatingMap (a.compLinearMap (D g⁻¹))
    map_add' := fun a b => AlternatingMap.ext fun v => (T g).map_add
      (a (fun j => D g⁻¹ (v j))) (b (fun j => D g⁻¹ (v j)))
    map_smul' := fun r a => AlternatingMap.ext fun v => (T g).map_smul r (a (fun j => D g⁻¹ (v j))) }
  map_one' := by
    apply LinearMap.ext
    intro a
    exact AlternatingMap.ext fun v => by
      change T 1 (a (fun j => D (1 : G)⁻¹ (v j))) = a v
      simp
  map_mul' g h := by
    apply LinearMap.ext
    intro a
    exact AlternatingMap.ext fun v => by
      change T (g * h) (a (fun j => D (g * h)⁻¹ (v j))) =
        T g (T h (a (fun j => D h⁻¹ (D g⁻¹ (v j)))))
      simp [Module.End.mul_apply]

end Representation

variable {μ ν lam : YoungDiagram} {ι κ R : Type*} [Fintype ι] [Fintype κ]
variable [CommRing R] [Algebra ℂ R]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
local notation "G" => Equiv.Perm ι × Equiv.Perm κ
local notation "Labels" => (ι ⊕ κ) × Fin 2
local notation "V" => (Labels →₀ R)
local notation "A" => MvPolynomial Labels R
local notation "M" => (A ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)
local notation "N" => (A ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)

variable (ι κ R) in
/-- Relabelling the coordinate basis is a representation of the two input permutation groups. -/
def directionRepresentation : Representation R G V where
  toFun g := Finsupp.lmapDomain R R (Prod.map (g.1.sumCongr g.2) id)
  map_one' := by
    apply (Finsupp.basisSingleOne : Module.Basis Labels R V).ext
    rintro ⟨i | j, d⟩ <;> simp
  map_mul' g h := by
    apply (Finsupp.basisSingleOne : Module.Basis Labels R V).ext
    rintro ⟨i | j, d⟩ <;> simp [Module.End.mul_apply]

/-- The induced action on a polynomial quotient satisfies the group law if its
values on representatives rename coordinates by the block permutations. -/
private def blockQuotientRepresentation (I : Ideal A) (e : G → (A ⧸ I) ≃ₐ[R] (A ⧸ I))
    (he : ∀ g f, e g (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I (rename (Prod.map (g.1.sumCongr g.2) id) f)) :
    Representation R G (A ⧸ I) where
  toFun g := (e g).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change e 1 (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I f
    rw [he]
    have hi : Prod.map ((1 : G).1.sumCongr (1 : G).2) (id : Fin 2 → Fin 2) = id := by
      funext z
      rcases z with ⟨i | j, d⟩ <;> rfl
    rw [hi, rename_id_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change e (g*h) (Ideal.Quotient.mk I f) = e g (e h (Ideal.Quotient.mk I f))
    rw [he, he, he, rename_rename]
    apply congrArg (Ideal.Quotient.mk I)
    apply congrArg (fun j : Labels → Labels => rename j f)
    funext z
    rcases z with ⟨i | j, d⟩ <;> rfl

/-- The block group acts on the ordered output by renaming its labels. -/
def outputRepresentation : Representation R G M :=
  blockQuotientRepresentation _ (fun g => orderedSpectrumFibreRelabel (g.1.sumCongr g.2) p)
    (fun g => orderedSpectrumFibreRelabel_mk (g.1.sumCongr g.2) p)

/-- The block group acts on the two-input product by independent relabelling, including
on fibres with repeated points. -/
def inputProductRepresentation : Representation R G N :=
  blockQuotientRepresentation _ (fun g => orderedSpectrumFibreProductRelabel g p₁ p₂)
    (fun g => orderedSpectrumFibreProductRelabel_mk g p₁ p₂)

/-- Simultaneous relabelling of the coordinate arguments and conjugation of the
coefficient Hom give the block action on all coordinate Koszul cochains. -/
def orderedCochainRepresentation (n : ℕ) : Representation R G (V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)) :=
  formRepresentation (directionRepresentation (ι := ι) (κ := κ) (R := R))
    (Representation.linHom (outputRepresentation p) (inputProductRepresentation p₁ p₂)) n

/-- A cochain is fixed by the induced representation exactly when it satisfies the
simultaneous equivariance condition defining the affine kernel complex. -/
theorem mem_orderedFibreInvariantCochains_iff_fixed (n : ℕ) (a : V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)) :
    a ∈ orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n ↔
      ∀ g : G, orderedCochainRepresentation p p₁ p₂ n g a = a := by
  let D := directionRepresentation (ι := ι) (κ := κ) (R := R)
  let U := outputRepresentation (ι := ι) (κ := κ) p
  let W := inputProductRepresentation (ι := ι) (κ := κ) p₁ p₂
  constructor
  · intro ha g
    apply AlternatingMap.ext
    intro v
    apply LinearMap.ext
    intro x
    change W g (a (fun j => D g⁻¹ (v j)) (U g⁻¹ x)) = a v x
    have h := ha g (fun j => D g⁻¹ (v j)) (U g⁻¹ x)
    change a (fun j => D g (D g⁻¹ (v j))) (U g (U g⁻¹ x)) = W g (a (fun j => D g⁻¹ (v j)) (U g⁻¹ x)) at h
    simpa only [Representation.self_inv_apply] using h.symm
  · intro ha g v x
    change a (fun j => D g (v j)) (U g x) = W g (a v x)
    have h := congrArg (fun b : V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N) => b (fun j => D g (v j)) (U g x)) (ha g)
    change W g (a (fun j => D g⁻¹ (D g (v j))) (U g⁻¹ (U g x))) = _ at h
    simpa only [Representation.inv_self_apply] using h.symm

/-- The Reynolds projection on the relative Koszul term in degree `n`. Its value is
the average of all simultaneous block relabellings, with the scalar denominator
taken in the ground field of the chart. -/
def orderedCochainAverage (n : ℕ) :
    (V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)) →ₗ[R] orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n := by
  classical
  let ρ := orderedCochainRepresentation (ι := ι) (κ := κ) p p₁ p₂ n
  let c := algebraMap ℂ R (Fintype.card G : ℂ)⁻¹
  refine (c • ∑ g : G, ρ g).codRestrict _ fun a => ?_
  apply (mem_orderedFibreInvariantCochains_iff_fixed p p₁ p₂ n _).mpr
  intro g
  change ρ g ((c • ∑ h : G, ρ h) a) = _
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, ← Module.End.mul_apply, ← map_mul]
  exact congrArg (c • ·) (Equiv.sum_comp (Equiv.mulLeft g) fun h => ρ h a)

/-- Averaging fixes each invariant cochain. Consequently the invariant term is a
direct summand over the original base ring in every degree. -/
theorem orderedCochainAverage_leftInverse (n : ℕ) :
    Function.LeftInverse (orderedCochainAverage (ι := ι) (κ := κ) p p₁ p₂ n)
      (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n).subtype := by
  classical
  intro a
  apply Subtype.ext
  change (algebraMap ℂ R (Fintype.card G : ℂ)⁻¹ • ∑ g : G, orderedCochainRepresentation p p₁ p₂ n g) a.val = a.val
  simp only [LinearMap.smul_apply, LinearMap.sum_apply,
    (mem_orderedFibreInvariantCochains_iff_fixed p p₁ p₂ n _).mp a.property, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℂ R), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), map_one, one_smul]

set_option maxHeartbeats 1500000 in
/-- The simultaneous relabelling of directions, output, and input product commutes
with the coordinate differential on all cochains. This strengthens preservation
of invariant cochains and permits averaging a chain homotopy. -/
theorem orderedCochainRepresentation_differential (n : ℕ) (g : G)
    (a : V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)) :
    orderedCochainRepresentation p p₁ p₂ (n+1) g (koszulCochainDifferential (coordinateKoszulAction M N) n a) =
      koszulCochainDifferential (coordinateKoszulAction M N) n (orderedCochainRepresentation p p₁ p₂ n g a) := by
  let P := Finsupp.linearCombination R (X : Labels → A)
  let D := directionRepresentation ι κ R
  let U := outputRepresentation (ι := ι) (κ := κ) p
  let W := inputProductRepresentation (ι := ι) (κ := κ) p₁ p₂
  let ρ := Representation.linHom U W
  have hP (k : G) (v : V) : P (D k v) = rename (Prod.map (k.1.sumCongr k.2) id) (P v) :=
    LinearMap.congr_fun (Finsupp.lmapDomain_linearCombination R _ (rename (R := R) (Prod.map (k.1.sumCongr k.2) id)).toLinearMap
      (fun j => rename_X _ j)) v
  have hu (k : G) (v : V) (x : M) : U k (P v • x) = P (D k v) • U k x := by
    rw [hP]
    exact orderedRelabel_smul (orderedSpectrumFibreRelabel (k.1.sumCongr k.2) p) k
      (orderedSpectrumFibreRelabel_mk _ p) (P v) x
  have hw (k : G) (v : V) (x : N) : W k (P v • x) = P (D k v) • W k x := by
    rw [hP]
    exact orderedRelabel_smul (orderedSpectrumFibreProductRelabel k p₁ p₂) k
      (orderedSpectrumFibreProductRelabel_mk _ p₁ p₂) (P v) x
  have hcomm (v : V) (φ : M →ₗ[R] N) (x : M) :
      W g (coordinateKoszulAction M N (D g⁻¹ v) φ (U g⁻¹ x)) = coordinateKoszulAction M N v (ρ g φ) x := by
    change W g (P (D g⁻¹ v) • φ (U g⁻¹ x) - φ (P (D g⁻¹ v) • U g⁻¹ x)) =
      P v • W g (φ (U g⁻¹ x)) - W g (φ (U g⁻¹ (P v • x)))
    rw [map_sub, hw, Representation.self_inv_apply, hu]
  apply AlternatingMap.ext
  intro v
  apply LinearMap.ext
  intro x
  change W g ((koszulCochainDifferential (coordinateKoszulAction M N) n a)
    (fun j => D g⁻¹ (v j)) (U g⁻¹ x)) = _
  simp only [koszulCochainDifferential_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, LinearMap.map_smul_of_tower]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg _ (hcomm (v i) (a (fun j => D g⁻¹ (i.removeNth v j))) x)

/-- The Reynolds projection is a cochain map: averaging before or after applying
the alternating coordinate differential gives the same invariant cochain. -/
theorem orderedCochainAverage_differential (n : ℕ) (a : V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)) :
    orderedCochainAverage p p₁ p₂ (n+1) (koszulCochainDifferential (coordinateKoszulAction M N) n a) =
      orderedFibreInvariantDifferential p p₁ p₂ n (orderedCochainAverage p p₁ p₂ n a) := by
  classical
  apply Subtype.ext
  let c := algebraMap ℂ R (Fintype.card G : ℂ)⁻¹
  change (c • ∑ g : G, orderedCochainRepresentation p p₁ p₂ (n+1) g) _ =
    koszulCochainDifferential (coordinateKoszulAction M N) n ((c • ∑ g : G, orderedCochainRepresentation p p₁ p₂ n g) a)
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, orderedCochainRepresentation_differential]

/-- On a chart where both finite ordered algebras are free, the invariant terms
are projective. Indeed the Hom and its coordinate forms are free, and the Reynolds
projection exhibits the invariant submodule as a direct summand in every degree. -/
theorem projective_orderedFibreInvariantCochains [Module.Free R M] [Module.Free R N] (n : ℕ) :
    Module.Projective R (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n) := by
  let := orderedSpectrumFibre_finite (ι := ι ⊕ κ) p
  let := orderedSpectrumFibreProduct_finite (ι := ι) (κ := κ) p₁ p₂
  let := free_coordinateForms (σ := Labels) (R := R) (E := M →ₗ[R] N) n
  exact Module.Projective.of_split _ (orderedCochainAverage (ι := ι) (κ := κ) p p₁ p₂ n)
    (LinearMap.ext (orderedCochainAverage_leftInverse (ι := ι) (κ := κ) p p₁ p₂ n))

/-- On a free chart, every term of the dual affine kernel complex is finite
projective. The dual of the Reynolds retraction splits it off the dual of a
finite free module. In particular the terms are flat on these opens. -/
theorem orderedDualKoszulTerm_finite_projective [Module.Free R M] [Module.Free R N] (n : ℕ) :
    let L := orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
    Module.Finite R (L.X n) ∧ Module.Projective R (L.X n) := by
  let := orderedSpectrumFibre_finite (ι := ι ⊕ κ) p
  let := orderedSpectrumFibreProduct_finite (ι := ι) (κ := κ) p₁ p₂
  let := free_coordinateForms (σ := Labels) (R := R) (E := M →ₗ[R] N) n
  let := finite_coordinateForms (σ := Labels) (R := R) (E := M →ₗ[R] N) n
  let I := orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n
  let r := orderedCochainAverage (ι := ι) (κ := κ) p p₁ p₂ n
  have hs : Function.LeftInverse I.subtype.dualMap r.dualMap := fun ℓ => LinearMap.ext fun x =>
    congrArg ℓ (orderedCochainAverage_leftInverse p p₁ p₂ n x)
  change Module.Finite R (Module.Dual R ↥I) ∧ Module.Projective R (Module.Dual R ↥I)
  exact ⟨Module.Finite.of_surjective I.subtype.dualMap hs.surjective,
    Module.Projective.of_split r.dualMap I.subtype.dualMap (LinearMap.ext hs)⟩

/-- Dualizing retains the bound of twice the number of ordered labels. All terms
strictly above that degree are zero, over any affine base. -/
theorem isZero_orderedDualKoszulTerm_above_dimension (n : ℕ)
    (hn : 2 * (Fintype.card ι + Fintype.card κ) < n) :
    CategoryTheory.Limits.IsZero ((orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).X n) := by
  let K := orderedFibreInvariantKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
  have : Subsingleton (K.X n) := ModuleCat.isZero_iff_subsingleton.mp
    (isZero_orderedFibreInvariantKoszulComplex_above_dimension p p₁ p₂ n hn)
  exact ModuleCat.isZero_iff_subsingleton.mpr (inferInstanceAs (Subsingleton (Module.Dual R (K.X n))))

omit [Fintype ι] [Fintype κ] in
/-- The action of a standard coordinate direction is the single multiplication
commutator for that variable. -/
private theorem coordinateKoszulAction_basis (T : Type*) [CommRing T] (B C : Type*) [AddCommGroup B] [AddCommGroup C]
      [Module T B] [Module T C] [Module (MvPolynomial Labels T) B] [Module (MvPolynomial Labels T) C]
      [IsScalarTower T (MvPolynomial Labels T) B] [IsScalarTower T (MvPolynomial Labels T) C]
      (φ : B →ₗ[T] C) (l : Labels) :
      coordinateKoszulAction B C (Finsupp.single l 1) φ = coordinateKoszulD₀ B C φ l := by
    apply LinearMap.ext
    intro x
    simp [coordinateKoszulAction_apply, coordinateKoszulD₀]

section Specialization

variable {S : Type*} [CommRing S] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S]
local notation "f" => IsScalarTower.toAlgHom ℂ R S
local notation "pₛ" => AlgHom.comp f p
local notation "q₁" => AlgHom.comp f p₁
local notation "q₂" => AlgHom.comp f p₂
local notation "Vₛ" => (Labels →₀ S)
local notation "Mₛ" => (MvPolynomial Labels S ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) pₛ)
local notation "Nₛ" => (MvPolynomial Labels S ⧸ orderedSpectrumFibreProductIdeal ι κ q₁ q₂)
local notation "homSpec" => orderedHomSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂

/-- Scalar extension on coefficient Hom intertwines conjugation by block permutations
on the source and target algebras, for every map before imposing invariance. -/
private theorem orderedHomSpecialize_conjugation (g : G) (φ : M →ₗ[R] N) :
    homSpec (Representation.linHom (outputRepresentation p) (inputProductRepresentation p₁ p₂) g φ) =
      Representation.linHom (outputRepresentation pₛ) (inputProductRepresentation q₁ q₂) g (homSpec φ) := by
  let hM := map_orderedSpectrumFibreIdeal (ι := ι ⊕ κ) p f
  let α := polynomialQuotientSpecialize hM
  let β := polynomialQuotientSpecialize (map_orderedSpectrumFibreProductIdeal (ι := ι) (κ := κ) p₁ p₂ f)
  let u := orderedSpectrumFibreRelabel (g⁻¹.1.sumCongr g⁻¹.2) p
  let u' := orderedSpectrumFibreRelabel (g⁻¹.1.sumCongr g⁻¹.2) pₛ
  let w := orderedSpectrumFibreProductRelabel g p₁ p₂
  let w' := orderedSpectrumFibreProductRelabel g q₁ q₂
  apply (isBaseChange_polynomialQuotientSpecialize hM).algHom_ext
  intro x
  refine (orderedHomSpecialize_apply (ι := ι) (κ := κ) (S := S) p p₁ p₂ _ x).trans ?_
  change β (w (φ (u x))) = w' (homSpec φ (u' (α x)))
  have hu : α (u x) = u' (α x) := orderedOutputSpecialize_relabel (ι := ι) (κ := κ) (S := S) p _ x
  have hw : β (w (φ (u x))) = w' (β (φ (u x))) := orderedInputProductSpecialize_relabel p₁ p₂ g _
  rw [hw, ← hu]
  exact congrArg w' (orderedHomSpecialize_apply (ι := ι) (κ := κ) (S := S) p p₁ p₂ φ (u x)).symm

/-- On a tuple of standard coordinate directions, extending an alternating cochain
extends its coefficient Hom value. This works with repeated directions as well. -/
private theorem specializeForm_on_basis (n : ℕ) (a : V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)) (v : Fin n → Labels) :
    specializeCoordinateForm (S := S) homSpec n a (fun j => Finsupp.single (v j) 1) =
      homSpec (a (fun j => Finsupp.single (v j) 1)) := by
  simpa only [specializeDirections_single] using specializeCoordinateForm_apply (S := S) homSpec n a
    (fun j => Finsupp.single (v j) 1)

/-- Specialization on the ambient alternating cochains is equivariant in every degree.
It commutes with permuting the coordinate labels and conjugating their Hom values. -/
private theorem specializeForm_blockAction (n : ℕ) (g : G) (a : V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)) :
    specializeCoordinateForm (S := S) homSpec n (orderedCochainRepresentation p p₁ p₂ n g a) =
      orderedCochainRepresentation pₛ q₁ q₂ n g (specializeCoordinateForm (S := S) homSpec n a) := by
  apply (Finsupp.basisSingleOne : Module.Basis Labels S Vₛ).ext_alternating
  intro v _
  let j := Prod.map (g⁻¹.1.sumCongr g⁻¹.2) (id : Fin 2 → Fin 2)
  let T := Representation.linHom (outputRepresentation (ι := ι) (κ := κ) p)
    (inputProductRepresentation (ι := ι) (κ := κ) p₁ p₂)
  let T' := Representation.linHom (outputRepresentation (ι := ι) (κ := κ) pₛ)
    (inputProductRepresentation (ι := ι) (κ := κ) q₁ q₂)
  rw [show (fun i => (Finsupp.basisSingleOne : Module.Basis Labels S Vₛ) (v i)) =
    (fun i => Finsupp.single (v i) 1) from rfl, specializeForm_on_basis]
  change homSpec (T g (a (fun i => Finsupp.lmapDomain R R j (Finsupp.single (v i) 1)))) =
    T' g (specializeCoordinateForm (S := S) homSpec n a (fun i => Finsupp.lmapDomain S S j (Finsupp.single (v i) 1)))
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [specializeForm_on_basis]
  exact orderedHomSpecialize_conjugation p p₁ p₂ g _

/-- Specialization of block-invariant cochains in all degrees. Equivariance of the
ambient map ensures that the specialized cochain lies in the invariant complex. -/
def orderedInvariantCochainSpecialize (n : ℕ) :
    orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n →ₗ[R]
      orderedFibreInvariantCochains (ι := ι) (κ := κ) pₛ q₁ q₂ n := by
  let I := orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n
  refine ((specializeCoordinateForm (S := S) homSpec n).comp I.subtype).codRestrict
    ((orderedFibreInvariantCochains (ι := ι) (κ := κ) pₛ q₁ q₂ n).restrictScalars R) ?_
  intro a
  apply (mem_orderedFibreInvariantCochains_iff_fixed pₛ q₁ q₂ n _).mpr
  intro g
  change orderedCochainRepresentation pₛ q₁ q₂ n g (specializeCoordinateForm (S := S) homSpec n a.val) = _
  rw [← specializeForm_blockAction, (mem_orderedFibreInvariantCochains_iff_fixed p p₁ p₂ n _).mp a.property]
  rfl

/-- Specializing an average gives the average of the specialized cochain, since
the same finite group and the same complex normalization act on both bases. -/
private theorem specializeCochain_average (n : ℕ) (a : V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)) :
    orderedInvariantCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ n
        (orderedCochainAverage p p₁ p₂ n a) =
      orderedCochainAverage pₛ q₁ q₂ n (specializeCoordinateForm (S := S) homSpec n a) := by
  classical
  let J := specializeCoordinateForm (σ := Labels) (S := S) homSpec n
  apply Subtype.ext
  change J ((algebraMap ℂ R (Fintype.card G : ℂ)⁻¹ • ∑ g : G, orderedCochainRepresentation p p₁ p₂ n g) a) =
    (algebraMap ℂ S (Fintype.card G : ℂ)⁻¹ • ∑ g : G, orderedCochainRepresentation pₛ q₁ q₂ n g) (J a)
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  rw [IsScalarTower.algebraMap_apply ℂ R S, IsScalarTower.algebraMap_smul S (algebraMap ℂ R _) ]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun g _ => specializeForm_blockAction p p₁ p₂ n g a)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- On a free output chart the entire invariant cochain module is obtained by tensoring
with the target ring. Permutation averaging commutes with coefficient change, so the
direct summand also specializes correctly at nonflat fibres. -/
theorem isBaseChange_orderedInvariantCochainSpecialize [Module.Free R M] (n : ℕ) :
    IsBaseChange S (orderedInvariantCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ n) := by
  let I := orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n
  let I' := orderedFibreInvariantCochains (ι := ι) (κ := κ) pₛ q₁ q₂ n
  have h := isBaseChange_specializeCoordinateForm (σ := Labels)
    (isBaseChange_orderedHomSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂) n
  exact isBaseChange_of_compatible_retractions (P := ↥I) (Q := ↥I')
    (E := V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)) (F := Vₛ [⋀^Fin n]→ₗ[S] (Mₛ →ₗ[S] Nₛ)) h
    (orderedInvariantCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ n)
    I.subtype (orderedCochainAverage p p₁ p₂ n) I'.subtype (orderedCochainAverage pₛ q₁ q₂ n)
    (orderedCochainAverage_leftInverse p p₁ p₂ n) (orderedCochainAverage_leftInverse pₛ q₁ q₂ n)
    (fun _ => rfl) (specializeCochain_average p p₁ p₂ n)

/-- In every degree the invariant cochain differential commutes with arbitrary
specialization. On a tuple of basis directions the differential is a signed sum
of coordinate commutators, each of which specializes on the two ordered algebras. -/
theorem orderedInvariantCochainSpecialize_differential (n : ℕ)
    (a : orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n) :
    orderedInvariantCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ (n+1)
        (orderedFibreInvariantDifferential p p₁ p₂ n a) =
      orderedFibreInvariantDifferential pₛ q₁ q₂ n
        (orderedInvariantCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ n a) := by
  apply Subtype.ext
  apply (Finsupp.basisSingleOne : Module.Basis Labels S Vₛ).ext_alternating
  intro v _
  change specializeCoordinateForm (S := S) homSpec (n+1)
      (koszulCochainDifferential (coordinateKoszulAction M N) n a.val) (fun i => Finsupp.single (v i) 1) =
    koszulCochainDifferential (coordinateKoszulAction Mₛ Nₛ) n (specializeCoordinateForm (S := S) homSpec n a.val)
      (fun i => Finsupp.single (v i) 1)
  rw [specializeForm_on_basis, koszulCochainDifferential_apply, koszulCochainDifferential_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.map_smul_of_tower]
  congr 1
  let b := a.val (fun j => Finsupp.single (i.removeNth v j) 1)
  rw [coordinateKoszulAction_basis R M N, coordinateKoszulAction_basis S Mₛ Nₛ]
  change homSpec (coordinateKoszulD₀ M N b (v i)) =
    coordinateKoszulD₀ Mₛ Nₛ
      (specializeCoordinateForm (S := S) homSpec n a.val (fun j => Finsupp.single (i.removeNth v j) 1)) (v i)
  rw [specializeForm_on_basis]
  exact orderedHomSpecialize_coordinate p p₁ p₂ b (v i)

/-- In degree zero the all-degree cochain specialization agrees with the map used
to specialize normalized trace. Both extend the Hom value at the empty tuple. -/
theorem orderedInvariantCochainSpecialize_zero (a : orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 0) :
    orderedInvariantCochainSpecialize (S := S) p p₁ p₂ 0 a = orderedInvariantZeroSpecialize (S := S) p p₁ p₂ a := by
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  let w := (0 : Fin 0 → V)
  have hv : v = fun j => specializeDirections (S := S) (w j) := Subsingleton.elim _ _
  rw [hv]
  exact specializeCoordinateForm_apply (S := S) homSpec 0 a.val w

/-- Specialize a functional on an invariant Koszul term by scalar extension on
its cochains. On an extended cochain it evaluates to the image of the original scalar. -/
def orderedDualCochainSpecialize [Module.Free R M] (n : ℕ) :=
  (isBaseChange_orderedInvariantCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ n).toDual

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- On a chart where both ordered algebras are free, the dual invariant terms commute
with every base change. Dualizing the Reynolds retraction realizes them as summands
of the duals of finite free ambient cochain modules. -/
theorem isBaseChange_orderedDualCochainSpecialize [Module.Free R M] [Module.Free R N] (n : ℕ) :
    IsBaseChange S (orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ n) := by
  let I := orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n
  let I' := orderedFibreInvariantCochains (ι := ι) (κ := κ) pₛ q₁ q₂ n
  let := orderedSpectrumFibre_finite (ι := ι ⊕ κ) p
  let := orderedSpectrumFibreProduct_finite (ι := ι) (κ := κ) p₁ p₂
  let := free_coordinateForms (σ := Labels) (R := R) (E := M →ₗ[R] N) n
  let := finite_coordinateForms (σ := Labels) (R := R) (E := M →ₗ[R] N) n
  have h := isBaseChange_specializeCoordinateForm (σ := Labels)
    (isBaseChange_orderedHomSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂) n
  exact isBaseChange_dual_of_retractions (P := ↥I) (Q := ↥I')
    (E := V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)) (F := Vₛ [⋀^Fin n]→ₗ[S] (Mₛ →ₗ[S] Nₛ)) h
    (isBaseChange_orderedInvariantCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ n)
    I.subtype (orderedCochainAverage p p₁ p₂ n) I'.subtype (orderedCochainAverage pₛ q₁ q₂ n)
    (orderedCochainAverage_leftInverse p p₁ p₂ n) (orderedCochainAverage_leftInverse pₛ q₁ q₂ n)
    (fun _ => rfl) (specializeCochain_average p p₁ p₂ n)

/-- The dual specialization maps commute with every boundary. On extended cochains
the assertion reduces to the cochain differential comparison by evaluation. -/
theorem orderedDualCochainSpecialize_boundary [Module.Free R M] (n : ℕ)
    (ℓ : Module.Dual R (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ (n+1))) :
    orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ n
        ((orderedFibreInvariantDifferential p p₁ p₂ n).dualMap ℓ) =
      (orderedFibreInvariantDifferential pₛ q₁ q₂ n).dualMap
        (orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ (n+1) ℓ) := by
  let h (j : ℕ) := isBaseChange_orderedInvariantCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ j
  apply (h n).algHom_ext
  intro a
  unfold orderedDualCochainSpecialize
  rw [IsBaseChange.toDual_comp_apply]
  change _ = (h (n+1)).toDual ℓ (orderedFibreInvariantDifferential pₛ q₁ q₂ n
    (orderedInvariantCochainSpecialize (S := S) p p₁ p₂ n a))
  rw [← orderedInvariantCochainSpecialize_differential, IsBaseChange.toDual_comp_apply]
  rfl

/-- The dual specialization sends the relative normalized trace representative to
the trace representative with the same rank parameter on the new base. -/
theorem orderedDualCochainSpecialize_trace [Module.Free R M] [Module.Free R N] (d : ℕ) :
    orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ 0
        (orderedFamilyTraceZeroCochain (ι := ι) (κ := κ) p p₁ p₂ d) =
      orderedFamilyTraceZeroCochain (ι := ι) (κ := κ) pₛ q₁ q₂ d := by
  apply (isBaseChange_orderedInvariantCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ 0).algHom_ext
  intro a
  unfold orderedDualCochainSpecialize
  rw [IsBaseChange.toDual_comp_apply, orderedInvariantCochainSpecialize_zero]
  exact (orderedFamilyTraceZeroCochain_specialize p p₁ p₂ d a).symm

end Specialization

end
end UnionCorr.Isospectral
