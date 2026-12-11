import StanleyConj.S6GeometricWeyl
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The exterior-cube diagonal torus

The normalizer quotient for the image of the diagonal torus of `GL_6` is the same
permutation group as for the full diagonal subgroup of the linear stabilizer.
The calculation does not use the full linear classification.

Source: Mickler, `positivity_notes.md`, version of 10 December 2026,
Proposition 57.1 and Theorem 58.4 (b).
-/

open Geo

namespace UnionCorr.S6

noncomputable section

private def diagonalGL (x : Fin 6 → ℂˣ) : GL (Fin 6) ℂ :=
  MonSymm.monMat 1 (fun i => x i) (fun i => (x i).ne_zero)

private theorem coe_diagonalGL (x : Fin 6 → ℂˣ) :
    (diagonalGL x : Matrix (Fin 6) (Fin 6) ℂ) = Matrix.diagonal (fun i => (x i : ℂ)) := by
  simp [diagonalGL, MonSymm.coe_monMat]

private def diagonalIntoGL : (Fin 6 → ℂˣ) →* GL (Fin 6) ℂ where
  toFun := diagonalGL
  map_one' := by apply Units.ext; simp [coe_diagonalGL]
  map_mul' x y := by
    apply Units.ext
    change (diagonalGL (x * y) : Matrix (Fin 6) (Fin 6) ℂ) =
      (diagonalGL x : Matrix (Fin 6) (Fin 6) ℂ) * diagonalGL y
    simp only [coe_diagonalGL, Matrix.diagonal_mul_diagonal]
    rfl

/-- The image of the diagonal subgroup of `GL_6` under the exterior cube. -/
def exteriorTorus : Subgroup (MonSymm.linSymm (Yideal 3)) :=
  (exteriorCube.comp diagonalIntoGL).range

private def tripleProduct (x : Fin 6 → ℂˣ) (m : YCoord 3) : ℂ :=
  ∏ i ∈ plSet m, (x i : ℂ)

private theorem exteriorDiagonal_matrix (x : Fin 6 → ℂˣ) :
    (((exteriorCube (diagonalGL x) : MonSymm.linSymm (Yideal 3)) : GL (YCoord 3) ℂ) :
      Matrix (YCoord 3) (YCoord 3) ℂ) = Matrix.diagonal (tripleProduct x) := by
  change exteriorCubeMatrix (diagonalGL x) = _
  apply pluckerMatrix_eq_of_mulVec
  intro z
  ext m
  rw [exteriorCubeMatrix_mulVec, coe_diagonalGL, torusWeights, Matrix.mulVec_diagonal]
  rfl

/-- The image of the diagonal subgroup of `GL₆` under the exterior cube consists of
diagonal matrices in the Pluecker coordinates. -/
theorem exteriorTorus_diagonal : ∀ a ∈ exteriorTorus,
    ((a : GL (YCoord 3) ℂ) : Matrix (YCoord 3) (YCoord 3) ℂ).IsDiag := by
  rintro _ ⟨x, rfl⟩
  change (((exteriorCube (diagonalGL x) : MonSymm.linSymm (Yideal 3)) : GL (YCoord 3) ℂ) :
    Matrix (YCoord 3) (YCoord 3) ℂ).IsDiag
  rw [exteriorDiagonal_matrix]
  exact Matrix.isDiag_diagonal _

/-- The exterior-cube diagonal torus separates the Pluecker coordinate lines, since
distinct three-subsets have distinct product characters. -/
theorem exteriorTorus_separates : MonSymm.SeparatesCoordinates exteriorTorus := by
  intro m m' h
  have hw : plSet m ≠ plSet m' := fun h' => h (plSet_injective h')
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ plSet m ↔ i ∈ plSet m') := by
    by_contra! hn
    exact hw (Finset.ext hn)
  let x (k : Fin 6) : ℂˣ := if k = i then Units.mk0 2 (by norm_num) else 1
  refine ⟨exteriorCube (diagonalGL x), ⟨x, rfl⟩, ?_⟩
  rw [exteriorDiagonal_matrix, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  simp only [tripleProduct, x, apply_ite Units.val, Units.val_one, Units.val_mk0,
    Finset.prod_ite_eq']
  by_cases hm : i ∈ plSet m <;> by_cases hm' : i ∈ plSet m' <;> simp_all

private theorem exists_tripleProduct_comp {e : Equiv.Perm (YCoord 3)}
    (he : e ∈ geomWeylGroup) (x : Fin 6 → ℂˣ) :
    ∃ y : Fin 6 → ℂˣ, tripleProduct x ∘ e = tripleProduct y := by
  obtain ⟨⟨s, b⟩, rfl⟩ : e ∈ gsSub := geomWeylGroup_eq ▸ he
  cases b
  · refine ⟨x ∘ s, ?_⟩
    funext m
    simp [Function.comp_apply, gsElt, tripleProduct, plSet_permE, Finset.prod_map]
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i : Fin 6, (x i : ℂ))
      (by decide : 0 < (3 : ℕ))
    have hr₀ : r ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 3 ≠ 0)] at hr
      exact (Finset.prod_ne_zero_iff.mpr (fun i _ => (x i).ne_zero)) hr.symm
    refine ⟨fun i => Units.mk0 r hr₀ * (x (s i))⁻¹, ?_⟩
    funext m
    simp only [Function.comp_apply, gsElt, if_true]
    rw [← complE_mul_permE, Equiv.Perm.mul_apply]
    simp only [tripleProduct, plSet_complE, Units.val_mul, Units.val_mk0,
      Units.val_inv_eq_inv_val, Finset.prod_mul_distrib, Finset.prod_const, plSet_card, hr]
    rw [Finset.prod_inv_distrib]
    have hp : (∏ i ∈ plSet (permE s m), (x i : ℂ)) = ∏ i ∈ plSet m, (x (s i) : ℂ) := by
      rw [plSet_permE, Finset.prod_map]
      rfl
    rw [← hp]
    rw [← div_eq_mul_inv, eq_div_iff (Finset.prod_ne_zero_iff.mpr (fun i _ => (x i).ne_zero))]
    rw [Finset.prod_compl_mul_prod]

private theorem mem_exterior_normalizer {a : MonSymm.linSymm (Yideal 3)}
    {e : Equiv.Perm (YCoord 3)} {c : YCoord 3 → ℂ}
    (he : e ∈ geomWeylGroup)
    (ha : ((a : GL (YCoord 3) ℂ) : Matrix (YCoord 3) (YCoord 3) ℂ) =
      Matrix.diagonal c * e.permMatrix ℂ) :
    a ∈ Subgroup.normalizer (exteriorTorus : Set (MonSymm.linSymm (Yideal 3))) := by
  have hconj (x : Fin 6 → ℂˣ) :
      ∃ y : Fin 6 → ℂˣ, a * exteriorCube (diagonalGL x) * a⁻¹ =
        exteriorCube (diagonalGL y) := by
    obtain ⟨y, hy⟩ := exists_tripleProduct_comp he x
    refine ⟨y, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change (a : GL (YCoord 3) ℂ).val *
      (exteriorCube (diagonalGL x) : GL (YCoord 3) ℂ).val * ((a : GL (YCoord 3) ℂ)⁻¹).val =
      (exteriorCube (diagonalGL y) : GL (YCoord 3) ℂ).val
    rw [exteriorDiagonal_matrix, exteriorDiagonal_matrix, MonSymm.monomial_conj_diagonal _ ha, hy]
  rw [Subgroup.mem_normalizer_iff]
  intro t
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hconj x
    exact ⟨y, hy.symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := exists_tripleProduct_comp (geomWeylGroup.inv_mem he) x
    obtain ⟨z, hz⟩ := hconj y
    have heq : exteriorCube (diagonalGL z) = exteriorCube (diagonalGL x) := by
      apply Subtype.ext
      apply Units.ext
      rw [exteriorDiagonal_matrix, exteriorDiagonal_matrix]
      congr 1
      funext m
      have hh := congrArg (fun w : MonSymm.linSymm (Yideal 3) =>
        ((w : GL (YCoord 3) ℂ) : Matrix (YCoord 3) (YCoord 3) ℂ) m m) hz
      change (((a : GL (YCoord 3) ℂ) : Matrix (YCoord 3) (YCoord 3) ℂ) *
        ((exteriorCube (diagonalGL y) : GL (YCoord 3) ℂ) : Matrix (YCoord 3) (YCoord 3) ℂ) *
        (((a : GL (YCoord 3) ℂ)⁻¹ : GL (YCoord 3) ℂ) : Matrix (YCoord 3) (YCoord 3) ℂ)) m m =
        ((exteriorCube (diagonalGL z) : GL (YCoord 3) ℂ) : Matrix (YCoord 3) (YCoord 3) ℂ) m m at hh
      rw [exteriorDiagonal_matrix, exteriorDiagonal_matrix, MonSymm.monomial_conj_diagonal _ ha,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hh
      have hy' := congrFun hy (e m)
      change tripleProduct x (e.symm (e m)) = tripleProduct y (e m) at hy'
      rw [e.symm_apply_apply] at hy'
      exact hh.symm.trans hy'.symm
    refine ⟨y, ?_⟩
    change exteriorCube (diagonalGL x) = a * t * a⁻¹ at hx
    rw [heq, hx] at hz
    have h := congrArg (fun w : MonSymm.linSymm (Yideal 3) => a⁻¹ * w * a) hz
    change exteriorCube (diagonalGL y) = t
    simpa [mul_assoc] using h

private theorem exteriorTorus_lifts (e : Equiv.Perm (YCoord 3))
    (he : e ∈ MonSymm.monSymm (Yideal 3)) :
    ∃ g : Subgroup.normalizer (exteriorTorus : Set (MonSymm.linSymm (Yideal 3))),
      MonSymm.normalizerPermutation exteriorTorus exteriorTorus_diagonal exteriorTorus_separates g = e := by
  obtain ⟨g, hg, c, hm⟩ := MonSymm.mem_monSymm_iff_linSymm.mp
    ((MonSymm.monSymm (Yideal 3)).inv_mem he)
  let a : MonSymm.linSymm (Yideal 3) := ⟨g, hg⟩
  have he' : e⁻¹ ∈ geomWeylGroup :=
    geomWeylGroup.inv_mem (monSymm_Yideal ▸ he)
  let g' : Subgroup.normalizer (exteriorTorus : Set (MonSymm.linSymm (Yideal 3))) :=
    ⟨a, mem_exterior_normalizer he' hm⟩
  exact ⟨g', (MonSymm.normalizerPermutation_eq _ _ _ g' hm).trans (inv_inv e)⟩

/-- The permutation of exterior-cube weight lines induced by the normalizer quotient. -/
def exteriorTorusPermutations : MonSymm.geometricWeylGroup exteriorTorus ≃* geomWeylGroup :=
  (MonSymm.weylEquivOfPermutations _ exteriorTorus_diagonal exteriorTorus_separates
    exteriorTorus_lifts).trans (MulEquiv.subgroupCongr monSymm_Yideal)

/-- For the image torus of the exterior cube, the geometric Weyl group is `S_6 x Z_2`. -/
def exteriorTorusWeyl :
    MonSymm.geometricWeylGroup exteriorTorus ≃*
      (Equiv.Perm (Fin 6) × Multiplicative (ZMod 2)) :=
  exteriorTorusPermutations.trans pluckerPermutationEquiv.symm

/-- The Weyl action on the coordinate characters of the exterior-cube torus agrees with
the permutation of coordinate lines given by `exteriorTorusPermutations`. -/
theorem exteriorTorus_smul_coordinateCharacter (w : MonSymm.geometricWeylGroup exteriorTorus)
    (m : YCoord 3) :
    w • MonSymm.coordinateCharacter exteriorTorus exteriorTorus_diagonal m =
      MonSymm.coordinateCharacter exteriorTorus exteriorTorus_diagonal
        ((exteriorTorusPermutations w).val m) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
  have h : (exteriorTorusPermutations (QuotientGroup.mk g)).val =
      MonSymm.normalizerPermutation exteriorTorus exteriorTorus_diagonal exteriorTorus_separates g :=
    MonSymm.weylEquivOfPermutations_mk _ _ _ exteriorTorus_lifts _
  rw [h]
  exact MonSymm.weyl_smul_coordinateCharacter _ _ _ _ _

/-- The character pulled back to the plane torus after applying the exterior-cube Weyl element.
Both sides are multiplied by three to express the result using integral zeta characters. -/
theorem exteriorTorus_zeta_action (ζ : Wt 3 →+ (TBasis →₀ ℤ))
    (w : MonSymm.geometricWeylGroup exteriorTorus) (m : YCoord 3) :
    let x := exteriorTorusWeyl w
    (3 : ℤ) • ζ (wY ((exteriorTorusPermutations w).val m)) =
      ∑ k ∈ plSet m, ζ (WeylInv.weylImage x.1 (decide (x.2.toAdd = 1)) k) := by
  dsimp only
  have h := congrArg Subtype.val
    (pluckerPermutationEquiv.apply_symm_apply (exteriorTorusPermutations w))
  change gsElt ((exteriorTorusWeyl w).1, decide ((exteriorTorusWeyl w).2.toAdd = 1)) =
    (exteriorTorusPermutations w).val at h
  rw [← h, ← map_zsmul, theta_plWt_image, map_sum]

private theorem sumHom_domCongr (s : Equiv.Perm (Fin 6)) (γ : Fin 6 →₀ ℤ) :
    sumHom (Finsupp.domCongr s γ) = sumHom γ := by
  change (∑ k, (Finsupp.domCongr s γ) k) = ∑ k, γ k
  simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  exact Equiv.sum_comp s.symm γ

private theorem domCongr_one6 (s : Equiv.Perm (Fin 6)) : Finsupp.domCongr s one6 = one6 := by
  rw [one6, map_sum]
  simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
  exact Equiv.sum_comp s (fun k => Finsupp.single k 1)

private def permL3 (s : Equiv.Perm (Fin 6)) : AddAut L3 where
  toFun x := ⟨Finsupp.domCongr s x.val, (mem_L3 _).2 (by
    rw [sumHom_domCongr]
    exact (mem_L3 _).1 x.property)⟩
  invFun x := ⟨Finsupp.domCongr s.symm x.val, (mem_L3 _).2 (by
    rw [sumHom_domCongr]
    exact (mem_L3 _).1 x.property)⟩
  left_inv x := Subtype.ext ((Finsupp.domCongr s).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((Finsupp.domCongr s).apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add (Finsupp.domCongr s) x.val y.val)

private def complL3 : AddAut L3 where
  toFun x := ⟨complD x.val, (mem_L3 _).2 (by
    rw [sumHom_complD]
    exact (mem_L3 _).1 x.property)⟩
  invFun x := ⟨complD x.val, (mem_L3 _).2 (by
    rw [sumHom_complD]
    exact (mem_L3 _).1 x.property)⟩
  left_inv x := Subtype.ext (complD_involutive x.val)
  right_inv x := Subtype.ext (complD_involutive x.val)
  map_add' x y := by
    apply Subtype.ext
    obtain ⟨a, ha⟩ := (mem_L3 _).1 x.property
    obtain ⟨b, hb⟩ := (mem_L3 _).1 y.property
    change complD (x.val + y.val) = complD x.val + complD y.val
    have h : sumHom (x.val + y.val) = 3 * (a + b) := by rw [map_add, ha, hb]; ring
    rw [complD_of_mem h, complD_of_mem ha, complD_of_mem hb, add_zsmul]
    abel

private theorem permL3_mul (s t : Equiv.Perm (Fin 6)) (x : L3) :
    permL3 (s * t) x = permL3 s (permL3 t x) := by
  apply Subtype.ext
  ext k
  simp [permL3, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.Perm.mul_def]

private theorem complL3_comm (s : Equiv.Perm (Fin 6)) (x : L3) :
    complL3 (permL3 s x) = permL3 s (complL3 x) := by
  obtain ⟨q, hq⟩ := (mem_L3 _).1 x.property
  apply Subtype.ext
  change complD (Finsupp.domCongr s x.val) = Finsupp.domCongr s (complD x.val)
  rw [complD_of_mem ((sumHom_domCongr s _).trans hq), complD_of_mem hq, map_sub, map_zsmul,
    domCongr_one6]

private theorem complementL3_sq (x : L3) : complL3 (complL3 x) = x :=
  Subtype.ext (complD_involutive x.val)

/-- The action of the exterior Weyl group on the integral lattice of vectors with sum
divisible by three. The complement acts by `complD` restricted to that lattice. -/
def pluckerLatticeAction :
    (Equiv.Perm (Fin 6) × Multiplicative (ZMod 2)) →* Multiplicative (AddAut L3) where
  toFun x := .ofAdd ((if x.2.toAdd = 1 then complL3 else AddEquiv.refl _) |>.trans (permL3 x.1))
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext x : 1
    change permL3 1 x = x
    apply Subtype.ext
    ext k
    rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    ext z : 1
    change permL3 (x.1 * y.1) ((if x.2.toAdd + y.2.toAdd = 1 then complL3 else AddEquiv.refl _) z) =
      permL3 x.1 ((if x.2.toAdd = 1 then complL3 else AddEquiv.refl _)
        (permL3 y.1 ((if y.2.toAdd = 1 then complL3 else AddEquiv.refl _) z)))
    rw [permL3_mul]
    have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hc x.2.toAdd with hx | hx <;> rcases hc y.2.toAdd with hy | hy <;>
      simp [hx, hy, show (1 : ZMod 2) + 1 = 0 by decide, complL3_comm, complementL3_sq]

/-- The integral character of a Pluecker coordinate. -/
def pluckerCharacter (m : YCoord 3) : L3 :=
  ⟨plWt m, (mem_L3 _).2 (sumHom_plWt m ▸ dvd_refl _)⟩

/-- The permutation and duality action on the integral character lattice sends a
Pluecker coordinate character to the character of the permuted coordinate. -/
theorem pluckerLatticeAction_apply_coordinate (x : Equiv.Perm (Fin 6) × Multiplicative (ZMod 2))
    (m : YCoord 3) :
    (pluckerLatticeAction x).toAdd (pluckerCharacter m) =
      pluckerCharacter ((pluckerPermutationEquiv x).val m) := by
  apply Subtype.ext
  change Finsupp.domCongr x.1 (((if x.2.toAdd = 1 then complL3 else AddEquiv.refl _)
    (pluckerCharacter m) : L3).val) = plWt (gsElt (x.1, decide (x.2.toAdd = 1)) m)
  by_cases h : x.2.toAdd = 1
  · simp only [h, if_true, decide_true, gsElt, Equiv.Perm.mul_apply, plWt_permE]
    congr 1
    change complD (plWt m) = plWt (complE m)
    exact (complD_of_mem (by rw [sumHom_plWt, mul_one])).trans (by rw [one_smul, plWt_complE])
  · simp only [h, if_false, decide_false, gsElt, Bool.false_eq_true, mul_one, plWt_permE]
    rfl

/-- The exterior torus normalizer quotient acts on integral zeta specializations. -/
abbrev exteriorZetaAction {M : Type*} [AddMonoid M] :
    MulAction (MonSymm.geometricWeylGroup exteriorTorus) (L3 →+ M) :=
  MonSymm.specializationAction (pluckerLatticeAction.comp exteriorTorusWeyl.toMonoidHom)

/-- The transformed zeta specialization evaluated on a Pluecker coordinate character is
the original specialization evaluated on the character of the inverse-permuted coordinate. -/
theorem exteriorZetaAction_apply_coordinate {M : Type*} [AddMonoid M]
    (w : MonSymm.geometricWeylGroup exteriorTorus) (ζ : L3 →+ M) (m : YCoord 3) :
    exteriorZetaAction.smul w ζ (pluckerCharacter m) =
      ζ (pluckerCharacter ((exteriorTorusPermutations w⁻¹).val m)) := by
  change ζ ((pluckerLatticeAction (exteriorTorusWeyl w⁻¹)).toAdd (pluckerCharacter m)) = _
  rw [pluckerLatticeAction_apply_coordinate]
  exact congrArg (fun g : geomWeylGroup => ζ (pluckerCharacter (g.val m)))
    (pluckerPermutationEquiv.apply_symm_apply _)

/-- The lattice action on three times a basis vector gives the substitution on the
individual parameters `theta (single k 1)`. -/
theorem theta_pluckerLatticeAction_basis
    (x : Equiv.Perm (Fin 6) × Multiplicative (ZMod 2)) (k : Fin 6) :
    let v : L3 := ⟨Finsupp.single k 3, (mem_L3 _).2 ⟨1, by
      rw [mul_one]
      change (∑ j, (Finsupp.single k (3 : ℤ)) j) = 3
      simp [Finsupp.single_apply]⟩⟩
    theta ((pluckerLatticeAction x).toAdd v).val =
      (3 : ℤ) • WeylInv.weylImage x.1 (decide (x.2.toAdd = 1)) k := by
  let v : Fin 6 →₀ ℤ := Finsupp.single k 3
  have hv : v = (3 : ℤ) • Finsupp.single k 1 := by simp [v, Finsupp.smul_single]
  dsimp only
  change theta (Finsupp.domCongr x.1 (((if x.2.toAdd = 1 then complL3 else AddEquiv.refl _)
    ⟨v, _⟩ : L3).val)) = _
  by_cases h : x.2.toAdd = 1
  · have hs : sumHom v = 3 * 1 := by rw [hv, map_zsmul, sumHom_single]; rfl
    simp only [h, if_true, decide_true, WeylInv.weylImage]
    change theta (Finsupp.domCongr x.1 (complD v)) = _
    rw [complD_of_mem hs, one_smul, map_sub, domCongr_one6, hv, map_zsmul, map_sub,
      map_zsmul, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single, one6, map_sum,
      WeylInv.theta_sum, smul_sub]
  · simp only [h, if_false, decide_false, WeylInv.weylImage]
    change theta (Finsupp.domCongr x.1 v) = _
    rw [hv, map_zsmul, map_zsmul, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
    rfl

end

end UnionCorr.S6
