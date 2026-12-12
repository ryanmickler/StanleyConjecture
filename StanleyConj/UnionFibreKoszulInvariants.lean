import StanleyConj.UnionKoszulComplex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# The block-invariant Koszul complex of three ordered families

In the affine model for Appendix F.1, independent permutations of the two input label
sets act on the coordinate directions and on both coefficient algebras over the common
affine base. Taking invariant cochains in every degree retains the exterior signs of
permuted directions. Over any affine base the degree-zero cohomology is the equivariant
ambient Hom, as in Step 4. Every such map acts by evaluation on zeroth dual homology.
On a complex fibre the trace class pairs to one with restriction on the containment
locus (Step 7).
-/

open CategoryTheory MvPolynomial

namespace UnionCorr.Isospectral

noncomputable section

/-- Zeroth homology of a nonnegative complex of modules is the quotient of the
zeroth term by the image of the first boundary. -/
def homologyZeroEquivQuotient {R : Type*} [Ring R] (L : ChainComplex (ModuleCat R) ℕ) :
    L.homology 0 ≃ₗ[R] ((L.X 0) ⧸ (L.d 1 0).hom.range) :=
  (L.isoHomologyι₀ ≪≫ (L.opcyclesIsCokernel 1 0 (by simp)).coconePointUniqueUpToIso
    (ModuleCat.cokernelIsColimit (L.d 1 0))).toLinearEquiv

/-- The canonical projection of the zeroth term to homology sends an element to its
ordinary quotient class under `homologyZeroEquivQuotient`. -/
theorem homologyZeroEquivQuotient_projection {R : Type*} [Ring R]
    (L : ChainComplex (ModuleCat R) ℕ) (x : L.X 0) :
    homologyZeroEquivQuotient L ((L.pOpcycles 0 ≫ L.isoHomologyι₀.inv) x) =
      (L.d 1 0).hom.range.mkQ x := by
  let e := (L.opcyclesIsCokernel 1 0 (by simp)).coconePointUniqueUpToIso
    (ModuleCat.cokernelIsColimit (L.d 1 0))
  have he : L.pOpcycles 0 ≫ e.hom = ModuleCat.ofHom (L.d 1 0).hom.range.mkQ :=
    Limits.IsColimit.comp_coconePointUniqueUpToIso_hom (L.opcyclesIsCokernel 1 0 (by simp))
      (ModuleCat.cokernelIsColimit (L.d 1 0)) Limits.WalkingParallelPair.one
  change ((L.pOpcycles 0 ≫ L.isoHomologyι₀.inv) ≫ (L.isoHomologyι₀ ≪≫ e).hom) x = _
  rw [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc, he]
  rfl

universe u v w
variable {μ ν lam : YoungDiagram} {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
section Family

variable {R : Type w} [CommRing R] [Algebra ℂ R]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)

local notation "V" => (((ι ⊕ κ) × Fin 2) →₀ R)
local notation "A" => MvPolynomial ((ι ⊕ κ) × Fin 2) R
local notation "M" => (A ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)
local notation "N" => (A ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)

/-- The action of a pair of block permutations on the free coordinate module, fixing
the two plane directions of each label. -/
def permuteDirections (g : Equiv.Perm ι × Equiv.Perm κ) : V →ₗ[R] V :=
  Finsupp.lmapDomain R R (Prod.map (g.1.sumCongr g.2) id)

/-- Invariant degree-`n` cochains. Permuting all coordinate arguments and the source
element has the same effect as permuting the result in the product fibre. -/
def orderedFibreInvariantCochains (n : ℕ) :
    Submodule R (V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)) where
  carrier := {a | ∀ (g : Equiv.Perm ι × Equiv.Perm κ) (v : Fin n → V) (x : M),
    a (fun j => permuteDirections g (v j)) (orderedSpectrumFibreRelabel (g.1.sumCongr g.2) p x) =
      orderedSpectrumFibreProductRelabel g p₁ p₂ (a v x)}
  zero_mem' := fun _ _ _ => (map_zero _).symm
  add_mem' := fun ha hb g v x => by simp only [AlternatingMap.add_apply, LinearMap.add_apply, map_add, ha g, hb g]
  smul_mem' := fun c _ ha g v x => by simp only [AlternatingMap.smul_apply, LinearMap.smul_apply, map_smul, ha g]

/-- The additive group on invariant cochains is inherited from the ambient alternating maps. -/
instance invariantCochainsAddCommGroup (n : ℕ) :
    AddCommGroup (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n) :=
  @Submodule.addCommGroup R (V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)) _ _ _ _

omit [Fintype ι] [Fintype κ] [Algebra ℂ R] in
/-- Relabelling a quotient intertwines multiplication by a polynomial with multiplication
by its renamed polynomial. This also holds on fibres with nilpotents. -/
theorem orderedRelabel_smul {I J : Ideal A} (e : (A ⧸ I) ≃ₐ[R] (A ⧸ J))
    (g : Equiv.Perm ι × Equiv.Perm κ)
    (he : ∀ f : A, e (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk J (rename (Prod.map (g.1.sumCongr g.2) id) f)) (f : A) (x : A ⧸ I) :
    e (f • x) = rename (Prod.map (g.1.sumCongr g.2) id) f • e x := by
  change e (Ideal.Quotient.mk I f * x) = Ideal.Quotient.mk J _ * e x
  rw [map_mul, he]

/-- The Koszul differential preserves independent block equivariance in every degree.
Permuting directions renames their linear polynomial, and both fibre actions intertwine
the resulting polynomial multiplications in each signed summand. -/
theorem koszulCochainDifferential_mem_invariants (n : ℕ)
    {a : V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)} (ha : a ∈ orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n) :
    koszulCochainDifferential (coordinateKoszulAction M N) n a ∈
      orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ (n + 1) := by
  intro g v x
  let e := orderedSpectrumFibreRelabel (g.1.sumCongr g.2) p
  let e' := orderedSpectrumFibreProductRelabel g p₁ p₂
  let P := Finsupp.linearCombination R (X : (ι ⊕ κ) × Fin 2 → A)
  let renameG : A →ₐ[R] A := rename (R := R) (Prod.map (g.1.sumCongr g.2) id)
  have hP (u : V) : P (permuteDirections g u) = renameG (P u) :=
    LinearMap.congr_fun (Finsupp.lmapDomain_linearCombination R _ renameG.toLinearMap
      (fun i => rename_X _ i)) u
  have hs (f : A) (m : M) : e (f • m) = renameG f • e m :=
    orderedRelabel_smul e g (orderedSpectrumFibreRelabel_mk _ p) f m
  have ht (f : A) (b : N) : e' (f • b) = renameG f • e' b :=
    orderedRelabel_smul e' g (orderedSpectrumFibreProductRelabel_mk g p₁ p₂) f b
  change _ = e'.toLinearMap _
  simp only [koszulCochainDifferential_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, LinearMap.map_smul_of_tower]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change P (permuteDirections g (v i)) • a _ (e x) - a _ (P (permuteDirections g (v i)) • e x) =
    e' (P (v i) • a (i.removeNth v) x - a (i.removeNth v) (P (v i) • x))
  rw [map_sub, ht, hP, ← hs]
  exact congrArg₂ (· - ·) (congrArg (renameG (P (v i)) • ·) (ha g (i.removeNth v) x))
    (ha g (i.removeNth v) (P (v i) • x))

/-- The differential on block-invariant cochains is the restriction of the ambient
coordinate differential in the same degree. -/
def orderedFibreInvariantDifferential (n : ℕ) :
    orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n →ₗ[R]
      orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ (n + 1) :=
  (koszulCochainDifferential (coordinateKoszulAction (σ := (ι ⊕ κ) × Fin 2) (R := R) M N) n).restrict
    (fun a ha => koszulCochainDifferential_mem_invariants (a := a) (ι := ι) (κ := κ) p p₁ p₂ n ha)

/-- The block-equivariant coordinate Koszul complex on the ordered output and product algebras
of any triple of affine chart families over a common base. At a complex point the same
construction gives the fixed-fibre complex, including at collisions. -/
def orderedFibreInvariantKoszulComplex :
    CochainComplex (ModuleCat.{max u v w} R) ℕ := by
  let term (n : ℕ) : ModuleCat.{max u v w} R :=
    ModuleCat.of R (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n)
  exact CochainComplex.of term
    (fun n => ModuleCat.ofHom (orderedFibreInvariantDifferential (ι := ι) (κ := κ) p p₁ p₂ n))
    (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      exact LinearMap.congr_fun (koszulCochainDifferential_sq _
        (coordinateKoszulAction_commute M N) n) a.val)

/-- On the ordered plane of `N` labels, every invariant Koszul term above degree
`2N` vanishes. The assertion concerns the terms themselves and applies to every
triple of affine chart families, including closed fibres with shared input support. -/
theorem isZero_orderedFibreInvariantKoszulComplex_above_dimension (n : ℕ)
    (hn : 2 * (Fintype.card ι + Fintype.card κ) < n) :
    Limits.IsZero ((orderedFibreInvariantKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).X n) := by
  have h := isZero_coordinateKoszulComplex_above_card (σ := (ι ⊕ κ) × Fin 2) (R := R) M N n (by
    simpa only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.mul_comm _ 2] using hn)
  have : Subsingleton (V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)) := ModuleCat.isZero_iff_subsingleton.mp h
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (inferInstanceAs (Subsingleton (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n)))

/-- The termwise linear dual of a nonnegative cochain complex of modules.
Precomposition reverses consecutive differentials, producing a nonnegative
chain complex over the same base. -/
def dualModuleCochainComplex {T : Type w} [CommRing T] (K : CochainComplex (ModuleCat.{u} T) ℕ) :
    ChainComplex (ModuleCat.{max u w} T) ℕ := by
  refine ChainComplex.of (fun n => ModuleCat.of T (Module.Dual T (K.X n)))
    (fun n => ModuleCat.ofHom (K.d n (n + 1)).hom.dualMap) ?_
  intro n
  apply ModuleCat.hom_ext
  change (K.d n (n+1)).hom.dualMap.comp (K.d (n+1) (n+2)).hom.dualMap = 0
  rw [LinearMap.dualMap_comp_dualMap, ← ModuleCat.hom_comp, K.d_comp_d]
  ext φ x
  exact φ.map_zero

/-- The chain complex obtained by dualizing the invariant cochain terms over the common affine
chart base. A cohomological coordinate differential becomes the homological boundary
by precomposition. This is the dual orientation in the fibre formula of Appendix F.1. -/
def orderedFibreDualKoszulComplex : ChainComplex (ModuleCat.{max u v w} R) ℕ :=
  dualModuleCochainComplex (orderedFibreInvariantKoszulComplex (ι := ι) (κ := κ) p p₁ p₂)

/-- The first differential of the block-invariant complex has kernel the equivariant
ambient Hom used in Appendix F.1, Step 4. A zero-form is a base-linear map, closedness
imposes polynomial linearity, and invariance is equivariance for the two blocks. -/
def orderedFibreHomEquivInvariantKernel :
    orderedFibreHom ι κ p p₁ p₂ ≃ₗ[R]
      (orderedFibreInvariantDifferential (ι := ι) (κ := κ) p p₁ p₂ 0).ker := by
  let E : (M →ₗ[R] N) ≃ₗ[R] (V [⋀^Fin 0]→ₗ[R] (M →ₗ[R] N)) :=
    AlternatingMap.constLinearEquivOfIsEmpty
  refine {
    toFun := fun φ => ⟨⟨E (φ.val.restrictScalars R), fun g _ x => φ.property g x⟩, ?_⟩
    invFun := fun b => ?_
    left_inv := fun φ => ?_
    right_inv := fun b => ?_
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  · apply Subtype.ext
    exact (coordinateKoszul_closed_zero_iff M N _).mpr (fun f x => φ.val.map_smul f x)
  · let φ := E.symm b.val.val
    have hc : koszulCochainDifferential (coordinateKoszulAction M N) 0 (E φ) = 0 := by
      rw [show E φ = b.val.val from E.apply_symm_apply _]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp b.property)
    refine ⟨{ toAddHom := φ.toAddHom
              map_smul' := (coordinateKoszul_closed_zero_iff M N φ).mp hc }, ?_⟩
    intro g x
    exact b.val.property g 0 x
  · rfl
  · exact Subtype.ext (Subtype.ext (E.apply_symm_apply b.val.val))

/-- Over any affine base the degree-zero cohomology of the block-invariant complex is the equivariant
ambient Hom. There are no incoming boundaries, and the first differential imposes
the intertwining relations for multiplication by the plane coordinates. -/
def orderedFibreInvariantH0EquivHom :
    ((orderedFibreInvariantKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).homology 0) ≃ₗ[R]
      orderedFibreHom ι κ p p₁ p₂ := by
  let K := orderedFibreInvariantKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
  let e := (K.cyclesIsKernel 0 1 (by simp)).conePointUniqueUpToIso
    (ModuleCat.kernelIsLimit (K.d 0 1))
  exact (K.isoHomologyπ₀.symm ≪≫ e).toLinearEquiv.trans
    (orderedFibreHomEquivInvariantKernel (ι := ι) (κ := κ) p p₁ p₂).symm

/-- Evaluation at a closed equivariant map annihilates every boundary in degree
zero of the dual complex. It therefore defines a functional on relative dual homology
over any affine base, including rings for which taking duals is not exact. -/
def orderedFamilyDualH0Evaluate (φ : orderedFibreHom ι κ p p₁ p₂) :
    Module.Dual R ((orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).homology 0) := by
  let L := orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
  let z := orderedFibreHomEquivInvariantKernel (ι := ι) (κ := κ) p p₁ p₂ φ
  let e : Module.Dual R (L.X 0) := LinearMap.applyₗ z.val
  have he : (L.d 1 0).hom.range ≤ LinearMap.ker e := by
    rintro _ ⟨b, rfl⟩
    let b' : Module.Dual R (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 1) := b
    change b' ((orderedFibreInvariantDifferential (ι := ι) (κ := κ) p p₁ p₂ 0) z.val) = 0
    rw [LinearMap.mem_ker.mp z.property, map_zero]
  exact ((L.d 1 0).hom.range.liftQ e he).comp (homologyZeroEquivQuotient L).toLinearMap

/-- Evaluation of a relative dual homology class represented by a zero-cochain is
ordinary evaluation on the closed map. Changing the representative by a boundary
leaves this value unchanged. -/
theorem orderedFamilyDualH0Evaluate_projection (φ : orderedFibreHom ι κ p p₁ p₂)
    (ℓ : Module.Dual R (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 0)) :
    let L := orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
    orderedFamilyDualH0Evaluate p p₁ p₂ φ ((L.pOpcycles 0 ≫ L.isoHomologyι₀.inv) ℓ) =
      ℓ ((orderedFibreHomEquivInvariantKernel (ι := ι) (κ := κ) p p₁ p₂ φ).val) := by
  intro L
  unfold orderedFamilyDualH0Evaluate
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [homologyZeroEquivQuotient_projection L ℓ]
  rfl

/-- Over a Noetherian affine base every invariant cochain module is finite.
Both ordered algebras are finite, and evaluation on tuples of coordinate basis
vectors embeds the cochains in a finite product of Noetherian Hom modules. -/
theorem finite_orderedFibreInvariantCochains [IsNoetherianRing R] (n : ℕ) :
    Module.Finite R (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n) := by
  let := orderedSpectrumFibre_finite (ι := ι ⊕ κ) p
  let := orderedSpectrumFibreProduct_finite (ι := ι) (κ := κ) p₁ p₂
  let b : Module.Basis ((ι ⊕ κ) × Fin 2) R V := Finsupp.basisSingleOne
  let ev : orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n →ₗ[R]
      ((Fin n → (ι ⊕ κ) × Fin 2) → (M →ₗ[R] N)) := {
    toFun := fun a v => a.val (fun j => b (v j))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective ev fun a c h =>
    Subtype.ext (b.ext_alternating fun v _ => congrFun h v)

/-- Zeroth homology of the dual complex is finite over a Noetherian affine base.
It is a quotient of the dual of the finite invariant zero-cochain module.
This gives the finiteness needed to apply Nakayama to the relative trace class. -/
theorem finite_orderedFamilyDualH0 [IsNoetherianRing R] :
    Module.Finite R ((orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).homology 0) := by
  let L := orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
  let := finite_orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 0
  have : Module.Finite R (L.X 0) :=
    inferInstanceAs (Module.Finite R (Module.Dual R (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 0)))
  exact Module.Finite.equiv (homologyZeroEquivQuotient L).symm

end Family

variable (p : ChartRing lam →ₐ[ℂ] ℂ) (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)

local notation "V" => (((ι ⊕ κ) × Fin 2) →₀ ℂ)
local notation "A" => OrderedBlockPlane ι κ
local notation "M" => (A ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)
local notation "N" => (A ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)

open scoped Classical in
/-- With one label per input box, the degree-zero cohomology of the constructed
complex has dimension one exactly when the product fibre lies in the output fibre.
At all other triples it has dimension zero. -/
theorem finrank_orderedFibreInvariantH0
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    Module.finrank ℂ ((orderedFibreInvariantKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).homology 0) =
      if orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂
        then 1 else 0 :=
  (orderedFibreInvariantH0EquivHom (ι := ι) (κ := κ) p p₁ p₂).finrank_eq.trans
    (finrank_orderedFibreHom p p₁ p₂ hι hκ)

/-- The zeroth homology of the dual fibre complex is canonically the dual of the
equivariant Hom. A boundary is precisely a functional annihilating the kernel of the
first cochain differential, so the quotient acts on equivariant maps by evaluation. -/
def orderedFibreDualH0EquivHomDual :
    ((orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).homology 0) ≃ₗ[ℂ]
      Module.Dual ℂ (orderedFibreHom ι κ p p₁ p₂) := by
  let L := orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
  let f := orderedFibreInvariantDifferential (ι := ι) (κ := κ) p p₁ p₂ 0
  let quotientEquiv := Submodule.quotEquivOfEq _ _ f.range_dualMap_eq_dualAnnihilator_ker
  exact (homologyZeroEquivQuotient L).trans (quotientEquiv.trans
    ((Subspace.quotAnnihilatorEquiv f.ker).trans
      (orderedFibreHomEquivInvariantKernel (ι := ι) (κ := κ) p p₁ p₂).dualMap))

/-- The map from degree-zero dual cochains to zeroth homology is restriction of
functionals to the equivariant Hom. This describes the class of an explicit
functional before passing to the quotient by dual boundaries. -/
theorem orderedFibreDualH0EquivHomDual_projection
    (ℓ : Module.Dual ℂ (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 0))
    (φ : orderedFibreHom ι κ p p₁ p₂) :
    let L := orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
    orderedFibreDualH0EquivHomDual (ι := ι) (κ := κ) p p₁ p₂
      ((L.pOpcycles 0 ≫ L.isoHomologyι₀.inv) ℓ) φ =
      ℓ ((orderedFibreHomEquivInvariantKernel (ι := ι) (κ := κ) p p₁ p₂ φ).val) := by
  let L := orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
  let f := orderedFibreInvariantDifferential (ι := ι) (κ := κ) p p₁ p₂ 0
  let z := orderedFibreHomEquivInvariantKernel (ι := ι) (κ := κ) p p₁ p₂ φ
  let q := Submodule.quotEquivOfEq _ _ f.range_dualMap_eq_dualAnnihilator_ker
  let eval := fun t => Subspace.quotAnnihilatorEquiv f.ker (q t) z
  exact congrArg eval (homologyZeroEquivQuotient_projection L ℓ)

/-- Normalized trace at one on the entire invariant zero-cochain space.
On a zero-form it evaluates the underlying base-linear map on the output unit
and takes the normalized multiplication trace in the product fibre. -/
def orderedFibreTraceZeroCochain :
    Module.Dual ℂ (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 0) where
  toFun a := normalizedTraceAtOne M N (a.val 0)
  map_add' a b := (normalizedTraceAtOne M N).map_add (a.val 0) (b.val 0)
  map_smul' c a := (normalizedTraceAtOne M N).map_smul c (a.val 0)

/-- At every containment point with the prescribed label counts, the class of the
trace zero-cochain in dual homology evaluates to one on restriction of functions.
This realizes the normalization in Appendix F.1, Step 7, on the dual fibre complex. -/
theorem orderedFibreDualH0_trace_restriction
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν))
    (h : orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂) :
    let L := orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
    orderedFibreDualH0EquivHomDual (ι := ι) (κ := κ) p p₁ p₂
      ((L.pOpcycles 0 ≫ L.isoHomologyι₀.inv) (orderedFibreTraceZeroCochain (ι := ι) (κ := κ) p p₁ p₂))
      (orderedFibreRestriction p p₁ p₂ h) = 1 := by
  exact (orderedFibreDualH0EquivHomDual_projection p p₁ p₂
    (orderedFibreTraceZeroCochain (ι := ι) (κ := κ) p p₁ p₂)
    (orderedFibreRestriction p p₁ p₂ h)).trans (orderedFibreHomAtOne_restriction p p₁ p₂ hι hκ h)

open scoped Classical in
/-- The dual fibre complex has one-dimensional zeroth homology on containment and
zero-dimensional zeroth homology elsewhere, for input label counts equal to the colengths. -/
theorem finrank_orderedFibreDualH0
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    Module.finrank ℂ ((orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).homology 0) =
      if orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂
        then 1 else 0 := by
  let H := orderedFibreHom ι κ p p₁ p₂
  let : AddCommGroup H := @Submodule.addCommGroup ℂ (M →ₗ[A] N) _ _ _ H
  exact (orderedFibreDualH0EquivHomDual (ι := ι) (κ := κ) p p₁ p₂).finrank_eq.trans
    ((show Module.finrank ℂ (Module.Dual ℂ H) = Module.finrank ℂ H from Subspace.dual_finrank_eq).trans
      (finrank_orderedFibreHom p p₁ p₂ hι hκ))

/-- At a containment point the class of normalized trace spans the zeroth homology
of the dual fibre complex. Its pairing with restriction certifies it is nonzero in
the one-dimensional space. This supplies the closed-fibre generator in Appendix F.1. -/
theorem orderedFibreDualH0_trace_spans
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν))
    (h : orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂) :
    let L := orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
    let t := (L.pOpcycles 0 ≫ L.isoHomologyι₀.inv) (orderedFibreTraceZeroCochain (ι := ι) (κ := κ) p p₁ p₂)
    ∀ z : L.homology 0, ∃ c : ℂ, c • t = z := by
  intro L t
  have ht : t ≠ 0 := by
    intro hz
    have hr : orderedFibreDualH0EquivHomDual (ι := ι) (κ := κ) p p₁ p₂ t
        (orderedFibreRestriction p p₁ p₂ h) = 1 := orderedFibreDualH0_trace_restriction p p₁ p₂ hι hκ h
    rw [hz, map_zero] at hr
    exact zero_ne_one hr
  apply (finrank_eq_one_iff_of_nonzero' t ht).mp
  simpa only [if_pos h] using finrank_orderedFibreDualH0 p p₁ p₂ hι hκ

end
end UnionCorr.Isospectral
