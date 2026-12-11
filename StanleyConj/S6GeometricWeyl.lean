import StanleyConj.GenGeometricWeyl
import StanleyConj.S6GeomDuality
import StanleyConj.S6MonSymmGen
import StanleyConj.S6WeylInvariance
import StanleyConj.UnionYnFacts
import StanleyConj.UnionStaircaseTC
import Mathlib.Data.ZMod.Basic

/-!
# The geometric Weyl group of the Pluecker cone at C = 2

The normalizer quotient of the diagonal subgroup of the linear stabilizer of `Yideal 3` is
`S_6 x Z_2`. Its permutation of the coordinate characters gives the zeta substitution of
`S6WeylInvariance.lean`. The full linear stabilizer is not classified here.

Source: Mickler, `positivity_notes.md`, version of 10 December 2026, Proposition 57.1 and
Theorem 58.4 (b).
-/

open MvPolynomial Geo

namespace UnionCorr.S6

noncomputable section

/-- The matrix of the exterior cube in the signed Pluecker coordinates. -/
def exteriorCubeMatrix (g : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (YCoord 3) (YCoord 3) ℂ :=
  fun i j => eps i * minorG g (plSet i) (plSet j) * eps j

/-- Multiplication by the exterior-cube matrix is the action `gT` in the signed Pluecker
coordinates of `Y_3`. -/
theorem exteriorCubeMatrix_mulVec (g : Matrix (Fin 6) (Fin 6) ℂ) (z : YCoord 3 → ℂ) :
    (exteriorCubeMatrix g).mulVec z = gT g z := by
  ext i
  simp only [Matrix.mulVec, dotProduct, exteriorCubeMatrix, gT, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Matrices on the Pluecker coordinate space are equal if they agree on every vector. -/
theorem pluckerMatrix_eq_of_mulVec {M N : Matrix (YCoord 3) (YCoord 3) ℂ}
    (h : ∀ z, M.mulVec z = N.mulVec z) : M = N := by
  ext i j
  simpa [Matrix.mulVec_single] using congrFun (h (Pi.single j 1)) i

/-- The exterior cube of the identity is the identity on the Pluecker coordinate space. -/
theorem exteriorCubeMatrix_one : exteriorCubeMatrix 1 = 1 := by
  apply pluckerMatrix_eq_of_mulVec
  intro z
  rw [exteriorCubeMatrix_mulVec, gL6Action.1, Matrix.one_mulVec, id_eq]

/-- The exterior-cube matrix construction respects multiplication, including for
noninvertible matrices. -/
theorem exteriorCubeMatrix_mul (g h : Matrix (Fin 6) (Fin 6) ℂ) :
    exteriorCubeMatrix (g * h) = exteriorCubeMatrix g * exteriorCubeMatrix h := by
  apply pluckerMatrix_eq_of_mulVec
  intro z
  rw [← Matrix.mulVec_mulVec, exteriorCubeMatrix_mulVec, exteriorCubeMatrix_mulVec,
    exteriorCubeMatrix_mulVec, gL6Action.2, Function.comp_apply]

/-- The exterior cube homomorphism from `GL_6` to the linear stabilizer of the Pluecker ideal. -/
def exteriorCube : GL (Fin 6) ℂ →* MonSymm.linSymm (Yideal 3) := by
  let f : Matrix (Fin 6) (Fin 6) ℂ →* Matrix (YCoord 3) (YCoord 3) ℂ :=
    { toFun := exteriorCubeMatrix, map_one' := exteriorCubeMatrix_one,
      map_mul' := exteriorCubeMatrix_mul }
  refine (Units.map f).codRestrict _ fun g => ?_
  change (Yideal 3).map (MonSymm.linSubst (Units.map f g)) ≤ Yideal 3
  have he : MonSymm.linSubst (Units.map f g) = gHom g := by
    apply MvPolynomial.algHom_ext
    intro m
    simp only [MonSymm.linSubst_X, gHom, aeval_X]
    rfl
  rw [he, MonSymm.map_le_iff]
  exact gL6Preserves g

/-- Signed Pluecker duality as an element of the linear stabilizer. -/
def pluckerDuality : MonSymm.linSymm (Yideal 3) := by
  have hc (m) : complC m ≠ 0 := by
    intro h
    have hm := complC_sq m
    rw [h, zero_mul] at hm
    exact zero_ne_one hm
  refine ⟨MonSymm.monMat complE complC hc, ?_⟩
  change (Yideal 3).map (MonSymm.linSubst _) ≤ Yideal 3
  rw [MonSymm.linSubst_eq_monHom _ _ _ (MonSymm.coe_monMat ..)]
  have he : MonSymm.monHom complE complC = sHom complE complC := (sHom_eq_monHom ..).symm
  rw [he, MonSymm.map_le_iff]
  intro f hf
  rw [KTT.mem_Yideal_iff]
  intro z hz
  rw [eval_sHom]
  exact mem_zeroLocus_iff.1 (Dset_subset_zeroLocus (sT_compl_mem_Dset hz)) f hf

/-- The missing linear classification, the affine form of Chow's theorem in these coordinates.
The exterior cube and the signed duality are already elements of the stabilizer. -/
def PluckerLinearClassification : Prop :=
  ∀ a : MonSymm.linSymm (Yideal 3), ∃ g : GL (Fin 6) ℂ,
    a = exteriorCube g ∨ a = pluckerDuality * exteriorCube g

private theorem minorG_of_exteriorCubeMatrix_one (g : Matrix (Fin 6) (Fin 6) ℂ)
    (hg : exteriorCubeMatrix g = 1) (m m' : YCoord 3) :
    minorG g (plSet m) (plSet m') = if m = m' then 1 else 0 := by
  have h := congrFun (congrFun hg m) m'
  simp only [exteriorCubeMatrix, Matrix.one_apply] at h
  by_cases h' : m = m'
  · subst m'
    rw [if_pos rfl]
    rw [if_pos rfl] at h
    rwa [mul_comm (eps m), mul_assoc, eps_sq, mul_one] at h
  · simp only [if_neg h'] at h ⊢
    have he (k) : eps k ≠ 0 := by
      intro hk
      have h := eps_sq k
      rw [hk, zero_mul] at h
      exact zero_ne_one h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (he m'))).resolve_left (he m)

private theorem uniform_cube_diagonal_of_exteriorCubeMatrix_one
    (g : Matrix (Fin 6) (Fin 6) ℂ) (hg : exteriorCubeMatrix g = 1) :
    g.IsDiag := by
  intro i j hij
  have hsep : ∀ i j : Fin 6, i ≠ j → ∃ m : YCoord 3, i ∉ plSet m ∧ j ∈ plSet m := by decide
  obtain ⟨m, hi, hj⟩ := hsep i j hij
  let A : Matrix (Fin 3) (Fin 3) ℂ := fun a b => g (plT m a) (plT m b)
  have hA : A.det = 1 := by
    have h := minorG_of_exteriorCubeMatrix_one g hg m m
    rw [minorG_plSet, if_pos rfl] at h
    exact h
  let v : Fin 3 → ℂ := fun b => g i (plT m b)
  let c := Matrix.vecMul v A⁻¹
  have hcv : Matrix.vecMul c A = v := by
    rw [show c = Matrix.vecMul v A⁻¹ from rfl, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ (by rw [hA]; exact isUnit_one), Matrix.vecMul_one]
  have hzero (k : Fin 3) : (A.updateRow k v).det = 0 := by
    let r := Function.update (plT m) k i
    have hr : Function.Injective r := by
      intro a b hab
      by_cases ha : a = k <;> by_cases hb : b = k
      · exact ha.trans hb.symm
      · have hh : i = plT m b := by simpa [r, ha, hb] using hab
        exact (hi (hh ▸ plT_mem m b)).elim
      · have hh : plT m a = i := by simpa [r, ha, hb] using hab
        exact (hi (hh ▸ plT_mem m a)).elim
      · exact plT_injective m a b (by simpa [r, ha, hb] using hab)
    let J : Finset (Fin 6) := Finset.univ.map ⟨r, hr⟩
    have hJ : J.card = 3 := by simp [J]
    let m' := plE.symm ⟨J, hJ⟩
    have hm' : plSet m' = J := plSet_plE_symm _
    have hmi : i ∈ plSet m' := by
      rw [hm']
      exact Finset.mem_map.mpr ⟨k, Finset.mem_univ _, by simp [r]⟩
    have hne : m' ≠ m := fun h => hi (h ▸ hmi)
    have hre (a : Fin 3) : r a ∈ plSet m' := by
      rw [hm']
      exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
    let f (a : Fin 3) := ((plSet m').orderIsoOfFin (plSet_card m')).symm ⟨r a, hre a⟩
    have hf (a) : plT m' (f a) = r a := by
      rw [plT_eq, ← Finset.coe_orderIsoOfFin_apply]
      dsimp only [f]
      rw [OrderIso.apply_symm_apply]
    let p : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.1 (fun a b hab =>
        hr ((hf a).symm.trans ((congrArg (plT m') hab).trans (hf b)))))
    let B : Matrix (Fin 3) (Fin 3) ℂ := fun a b => g (plT m' a) (plT m b)
    have hB : B.det = 0 := by
      simpa only [minorG_plSet, if_neg hne] using minorG_of_exteriorCubeMatrix_one g hg m' m
    have he : A.updateRow k v = B.submatrix p id := by
      ext a b
      change A.updateRow k v a b = g (plT m' (f a)) (plT m b)
      rw [hf, Matrix.updateRow_apply]
      by_cases h : a = k <;> simp [A, v, r, h]
    rw [he, Matrix.det_permute, hB, mul_zero]
  have hv : v = ∑ k, (c k) • A k := by
    ext b
    rw [← hcv]
    simp [Matrix.vecMul, dotProduct]
  have hc (k) : c k = 0 := by
    have hk := hzero k
    rw [hv, Matrix.det_updateRow_sum, hA, smul_eq_mul, mul_one] at hk
    exact hk
  obtain ⟨k, rfl⟩ := (mem_plSet_iff m j).mp hj
  change v k = 0
  rw [hv]
  simp [hc]

set_option maxRecDepth 100000 in
private theorem plucker_product_const (d : Fin 6 → ℂ)
    (hd : ∀ m : YCoord 3, ∏ k ∈ plSet m, d k = 1) :
    ∃ c : ℂ, (∀ k, d k = c) ∧ c ^ 3 = 1 := by
  have hsets : ∀ i j : Fin 6, i ≠ j → ∃ u v : Finset (Fin 6),
      u.card = 3 ∧ v.card = 3 ∧ i ∈ u ∧ j ∈ v ∧ u.erase i = v.erase j := by decide
  have hprod (u : Finset (Fin 6)) (hu : u.card = 3) : ∏ k ∈ u, d k = 1 := by
    simpa only [plSet_plE_symm] using hd (plE.symm ⟨u, hu⟩)
  have h (k : Fin 6) : d k = d 0 := by
    by_cases hk : k = 0
    · rw [hk]
    · obtain ⟨u, v, hu, hv, hku, h0v, he⟩ := hsets k 0 hk
      have h₁ := hprod u hu
      have h₂ := hprod v hv
      rw [← Finset.mul_prod_erase _ _ hku] at h₁
      rw [← Finset.mul_prod_erase _ _ h0v, ← he] at h₂
      have hne : (∏ l ∈ u.erase k, d l) ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at h₁
        exact zero_ne_one h₁
      exact mul_right_cancel₀ hne (h₁.trans h₂.symm)
  refine ⟨d 0, h, ?_⟩
  simpa only [h, Finset.prod_const, plSet_card] using hd .ap

/-- The kernel of the exterior cube consists of scalar matrices with scalar a cube root of
unity. Thus the exterior cube action on the cone is not a faithful `GL_6` action. -/
theorem exteriorCube_eq_one_iff (g : GL (Fin 6) ℂ) :
    exteriorCube g = 1 ↔ ∃ c : ℂ, c ^ 3 = 1 ∧
      (g : Matrix (Fin 6) (Fin 6) ℂ) = Matrix.diagonal (fun _ => c) := by
  have hcoe : (((exteriorCube g : MonSymm.linSymm (Yideal 3)) : GL (YCoord 3) ℂ) :
      Matrix (YCoord 3) (YCoord 3) ℂ) = exteriorCubeMatrix g := rfl
  constructor
  · intro h
    have hM : exteriorCubeMatrix g = 1 := by rw [← hcoe, h]; rfl
    have hd := uniform_cube_diagonal_of_exteriorCubeMatrix_one g hM
    have hp (m) : ∏ k ∈ plSet m, (g : Matrix (Fin 6) (Fin 6) ℂ).diag k = 1 := by
      have hm := minorG_of_exteriorCubeMatrix_one g hM m m
      have hdiag := minorG_diagonal (g : Matrix (Fin 6) (Fin 6) ℂ).diag m m
      rw [hd.diagonal_diag, if_pos rfl] at hdiag
      rw [if_pos rfl] at hm
      exact hdiag.symm.trans hm
    obtain ⟨c, hc, hc₃⟩ := plucker_product_const _ hp
    exact ⟨c, hc₃, hd.diagonal_diag.symm.trans (congrArg Matrix.diagonal (funext hc))⟩
  · rintro ⟨c, hc, hg⟩
    apply Subtype.ext
    apply Units.ext
    change _ = (1 : Matrix (YCoord 3) (YCoord 3) ℂ)
    rw [hcoe, hg]
    apply pluckerMatrix_eq_of_mulVec
    intro z
    ext m
    rw [exteriorCubeMatrix_mulVec, torusWeights, Matrix.one_mulVec, Finset.prod_const, plSet_card,
      hc, one_mul]

/-- The Pluecker weight is the indicator of the indexing three-subset, so it determines
the coordinate. -/
theorem plWt_injective : Function.Injective plWt := by
  intro m m' h
  apply plSet_injective
  ext k
  have h' := congrArg (fun x : Fin 6 →₀ ℤ => x k) h
  simp only [plWt, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at h'
  by_cases h₁ : k ∈ plSet m <;> by_cases h₂ : k ∈ plSet m' <;> simp_all

/-- The lattice grading of `Y_3` assigns distinct weights to distinct coordinates,
by the identification with Pluecker weights. -/
theorem wY3_injective : Function.Injective (wY (n := 3)) := by
  intro m m' h
  apply plWt_injective
  apply torusIdentification.2
  rw [torusIdentification.1, torusIdentification.1, h]

/-- The diagonal symmetries of the Pluecker ideal separate the coordinate lines, since
the homogeneous grading `wY` has distinct weights at `n = 3`. -/
theorem diagonalY3_separates : MonSymm.SeparatesCoordinates (MonSymm.diagonalSymm (Yideal 3)) :=
  MonSymm.separatesCoordinates_of_grading _ wY (StairTC.Yideal_homogeneous 3) wY3_injective

/-- The Pluecker ideal of `Y_3` is its own tangent-cone ideal at the origin. -/
theorem tangentConeIdeal_Y3 : tangentConeIdeal (Yideal 3) = Yideal 3 := by
  let χ : Wt 3 →+ ℤ := PLem.chiOf (fun
    | .row _ => 1
    | .col _ => 0
    | .beta => 2)
  have hχ (m : YCoord 3) : χ (wY m) = 1 := by
    rcases m with _ | (_ | _ | _) <;>
      norm_num [χ, wY, wP, PLem.chiOf_hookLp, PLem.chiOf_tt, PLem.chiOf_bet]
  have hhom := StairTC.isHomogeneousIdeal_comp wY ((Finsupp.singleAddHom ()).comp χ)
    (Yideal 3) (StairTC.Yideal_homogeneous 3)
  have hw : (fun m : YCoord 3 => ((Finsupp.singleAddHom ()).comp χ) (wY m)) =
      fun _ => Finsupp.single () (1 : ℤ) := by
    funext m
    change Finsupp.single () (χ (wY m)) = _
    rw [hχ]
  rw [hw] at hhom
  have hh (k : ℕ) (f : MvPolynomial (YCoord 3) ℂ) :
      homogeneousComponent k f =
        weightedHomogeneousComponent (fun _ => Finsupp.single () (1 : ℤ))
          (Finsupp.single () (k : ℤ)) f := by
    ext d
    rw [coeff_homogeneousComponent, coeff_weightedHomogeneousComponent]
    have hd : (Finsupp.weight (fun _ : YCoord 3 => Finsupp.single () (1 : ℤ))) d =
        Finsupp.single () (d.degree : ℤ) := by
      rw [Finsupp.weight_apply, Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
      simp [Finsupp.sum, Finsupp.smul_single]
      exact (map_sum (Finsupp.singleAddHom ()) (fun i => (d i : ℤ)) d.support).symm
    rw [hd]
    simp
  have hcomp (k : ℕ) (f : MvPolynomial (YCoord 3) ℂ) (hf : f ∈ Yideal 3) :
      homogeneousComponent k f ∈ Yideal 3 := by
    rw [hh]
    exact hhom f hf _
  apply le_antisymm
  · rw [tangentConeIdeal, Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact hcomp _ _ hf
  · intro f hf
    rw [StairTC.mem_tangentConeIdeal_iff]
    intro k
    refine ⟨homogeneousComponent k f, hcomp k f hf, ?_, ?_⟩
    · rw [StairTC.mem_degGe_iff_coeff]
      intro d hd
      rw [coeff_homogeneousComponent, if_neg (ne_of_lt hd)]
    · ext d
      simp only [coeff_homogeneousComponent]
      split_ifs <;> rfl

/-- The normalizer quotient of the diagonal symmetries of `Y_3`, acting on coordinate lines. -/
def pluckerWeylEquiv :
    MonSymm.geometricWeylGroup (MonSymm.diagonalSymm (Yideal 3)) ≃* geomWeylGroup :=
  (MonSymm.diagonalWeylEquiv diagonalY3_separates).trans
    (MulEquiv.subgroupCongr monSymm_Yideal)

private theorem boolOfZMod_add : ∀ a b : ZMod 2,
    (decide (a + b = 1) : Bool) = xor (decide (a = 1)) (decide (b = 1)) := by decide

/-- Permutations of the six indices and complementation of the Pluecker labels. -/
def pluckerPermutationEquiv : (Equiv.Perm (Fin 6) × Multiplicative (ZMod 2)) ≃* geomWeylGroup := by
  let p (x : Equiv.Perm (Fin 6) × Multiplicative (ZMod 2)) :=
    gsElt (x.1, decide (x.2.toAdd = 1))
  have hp (x) : p x ∈ geomWeylGroup := by
    rw [geomWeylGroup_eq]
    exact ⟨_, rfl⟩
  let f : (Equiv.Perm (Fin 6) × Multiplicative (ZMod 2)) →* geomWeylGroup :=
    { toFun := fun x => ⟨p x, hp x⟩
      map_one' := by
        apply Subtype.ext
        change gsElt (1, decide ((0 : ZMod 2) = 1)) = 1
        simp [gsElt, permE_one]
      map_mul' := fun x y => by
        apply Subtype.ext
        change gsElt (x.1 * y.1, decide (x.2.toAdd + y.2.toAdd = 1)) = p x * p y
        rw [boolOfZMod_add, gsElt_mul] }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have hxy := gsElt_injective (congrArg Subtype.val h)
    have h₁ : x.1 = y.1 := congrArg (fun z : Equiv.Perm (Fin 6) × Bool => z.1) hxy
    refine Prod.ext h₁ ?_
    apply Multiplicative.toAdd.injective
    have h₂ := congrArg (fun z : Equiv.Perm (Fin 6) × Bool => z.2) hxy
    exact (by decide : Function.Injective (fun a : ZMod 2 => (decide (a = 1) : Bool))) h₂
  · intro x
    have hx : x.val ∈ gsSub := geomWeylGroup_eq ▸ x.property
    obtain ⟨⟨s, b⟩, hb⟩ := hx
    refine ⟨(s, Multiplicative.ofAdd (if b then 1 else 0)), Subtype.ext ?_⟩
    change p _ = _
    cases b <;> simpa [p] using hb

/-- The diagonal normalizer quotient of the Pluecker cone is `S_6 x Z_2`. -/
def pluckerGeometricWeyl :
    MonSymm.geometricWeylGroup (MonSymm.diagonalSymm (Yideal 3)) ≃*
      (Equiv.Perm (Fin 6) × Multiplicative (ZMod 2)) :=
  pluckerWeylEquiv.trans pluckerPermutationEquiv.symm

/-- Three times the lattice weight of the coordinate transformed by the index permutation
`s` and optional duality `b` is the sum of the corresponding zeta weights over the original
coordinate's three-subset. -/
theorem theta_plWt_image (s : Equiv.Perm (Fin 6)) (b : Bool) (m : YCoord 3) :
    (3 : ℤ) • wY (gsElt (s, b) m) = ∑ k ∈ plSet m, WeylInv.weylImage s b k := by
  have hperm : theta (plWt (permE s m)) = ∑ k ∈ plSet m, theta (Finsupp.single (s k) 1) := by
    rw [plWt_permE]
    change theta (Finsupp.domCongr s (∑ k ∈ plSet m, Finsupp.single k 1)) = _
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by simp [Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_single]
  rw [← torusIdentification.1]
  cases b
  · simpa [gsElt, WeylInv.weylImage] using hperm
  · simp only [gsElt, if_true, WeylInv.weylImage]
    rw [← complE_mul_permE, Equiv.Perm.mul_apply, plWt_complE, map_sub, hperm, one6, map_sum,
      WeylInv.theta_sum, Finset.sum_sub_distrib, Finset.sum_const, plSet_card]
    rfl

/-- The zeta characters on the coordinate lines after the Weyl substitution. The right side
uses integral characters, namely three times the six rational Pluecker parameters. -/
theorem plucker_zeta_action (ζ : Wt 3 →+ (TBasis →₀ ℤ))
    (w : MonSymm.geometricWeylGroup (MonSymm.diagonalSymm (Yideal 3))) (m : YCoord 3) :
    let x := pluckerGeometricWeyl w
    (3 : ℤ) • ζ (wY ((pluckerWeylEquiv w).val m)) =
      ∑ k ∈ plSet m, ζ (WeylInv.weylImage x.1 (decide (x.2.toAdd = 1)) k) := by
  dsimp only
  have h := congrArg Subtype.val
    (pluckerPermutationEquiv.apply_symm_apply (pluckerWeylEquiv w))
  change gsElt ((pluckerGeometricWeyl w).1, decide ((pluckerGeometricWeyl w).2.toAdd = 1)) =
    (pluckerWeylEquiv w).val at h
  rw [← h, ← map_zsmul, theta_plWt_image, map_sum]

/-- Invariance of the universal cone factor after Weyl substitution in its six rational
parameters. The specialization need not come from a partition. -/
theorem specialize_classG_weyl {A : Type*} [CommRing A] [Algebra ℚ A] (ζ : Fin 6 → A)
    (s : Equiv.Perm (Fin 6)) (b : Bool) :
    aeval (fun k => if b then algebraMap ℚ A (1 / 3) * (∑ j, ζ j) - ζ (s k)
      else ζ (s k)) classG = aeval ζ classG := by
  cases b
  · change aeval (ζ ∘ s) classG = aeval ζ classG
    rw [← aeval_rename, s6Invariance s]
  · let ξ : Fin 6 → A := fun k => aeval ζ (complF (X k))
    have h : (fun k => if true then algebraMap ℚ A (1 / 3) * (∑ j, ζ j) - ζ (s k)
        else ζ (s k)) = ξ ∘ s := by
      funext k
      simp [ξ, complF]
    rw [h, ← aeval_rename, s6Invariance s]
    have hcomp : aeval ξ = (aeval ζ).comp complF := by
      apply MvPolynomial.algHom_ext
      intro k
      simp [ξ]
    rw [hcomp, AlgHom.comp_apply]
    exact congrArg (aeval ζ) (show complF classG = classG from complementInvariance)

end

end UnionCorr.S6
