import StanleyConj.UnionMacTorKoszul
import StanleyConj.GenMonSymmLemmas

/-!
# The action of the linear stabilizer on Koszul Tor

Substitution is a right action. In the volume form description of the
Koszul terms it acts on values by substitution, on arguments by the
inverse, and on the volume form by the determinant. All three factors
are needed to recover the weights of the original exterior powers.
-/

open Module MvPolynomial UnionCorr.Isospectral
namespace UnionCorr.ConeTor
open MonSymm
noncomputable section

variable {σ : Type} [Fintype σ] [DecidableEq σ] (I : Ideal (MvPolynomial σ ℂ))
local notation "B" => (MvPolynomial σ ℂ ⧸ I)
local notation "G" => (linSymm I)

/-- Linear substitution on the space spanned by the variables. -/
def direction (g : G) : End ℂ (σ →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun i =>
    ∑ j, (g.val.val i j) • Finsupp.single j 1

/-- The image of a coordinate is the corresponding row of the matrix. -/
theorem direction_single (g : G) (i : σ) :
    direction I g (Finsupp.single i 1) = ∑ j, g.val.val i j • Finsupp.single j 1 := by
  simp [direction]

/-- The coordinate directions form a right representation. -/
def directions : Action G (σ →₀ ℂ) where
  op := direction I
  one := by
    suffices h : direction I 1 = LinearMap.id from fun x => LinearMap.congr_fun h x
    apply (Finsupp.basisSingleOne : Basis σ ℂ (σ →₀ ℂ)).ext
    intro i
    simp [direction_single, Matrix.one_apply]
  mul g h := by
    suffices e : direction I (g * h) = (direction I h).comp (direction I g) from
      fun x => LinearMap.congr_fun e x
    apply (Finsupp.basisSingleOne : Basis σ ℂ (σ →₀ ℂ)).ext
    intro i
    change direction I (g * h) (Finsupp.single i 1) = direction I h (direction I g (Finsupp.single i 1))
    simp only [direction_single, Subgroup.coe_mul,
      Units.val_mul, Matrix.mul_apply, Finset.sum_smul,
      map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]

/-- The stabilizer preserves the ideal, hence acts on the coordinate algebra. -/
def subst (g : G) : B →ₐ[ℂ] B :=
  Ideal.quotientMapₐ I (linSubst g.val) (Ideal.map_le_iff_le_comap.mp g.property)

/-- Substitution on the coordinate algebra of the cone. -/
def onRing : Action G B where
  op g := (subst I g).toLinearMap
  one x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (linSubst 1 p) = _
    rw [linSubst_one]
    rfl
  mul g h x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (linSubst (g.val * h.val) p) = _
    rw [← linSubst_comp]
    rfl

/-- Taking linear forms in the quotient intertwines the two actions. -/
theorem subst_coord (g : G) (v : σ →₀ ℂ) :
    subst I g (coord I v) = coord I (direction I g v) := by
  suffices e : (subst I g).toLinearMap.comp (coord I) = (coord I).comp (direction I g) from
    LinearMap.congr_fun e v
  apply (Finsupp.basisSingleOne : Basis σ ℂ (σ →₀ ℂ)).ext
  intro i
  simp [direction_single, coord]
  change Ideal.Quotient.mk I (linSubst g.val (X i)) = _
  simp only [linSubst_X, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (congrArg (· * Ideal.Quotient.mk I (X j)) ((Ideal.Quotient.mkₐ ℂ I).commutes (g.val.val i j))).trans
    (Algebra.smul_def (g.val.val i j) (Ideal.Quotient.mk I (X j))).symm

/-- The action on the n-th Koszul term, including the determinant factor. -/
def onForms (n : ℕ) : Action G (Cochain I n) where
  op g :=
    { toFun := fun a => g.val.val.det • (subst I g).toLinearMap.compAlternatingMap
        (a.compLinearMap (direction I g⁻¹))
      map_add' := by
        intro a b
        ext v
        simp [smul_add]
      map_smul' := by
        intro r a
        ext v
        simp [smul_comm r] }
  one a := by
    ext v
    have e : direction I 1 = LinearMap.id := LinearMap.ext (directions I).one
    have f (x : B) : subst I 1 x = x := (onRing I).one x
    simp [e, f]
  mul g h a := by
    ext v
    have e (x : σ →₀ ℂ) : direction I (h⁻¹ * g⁻¹) x =
        direction I g⁻¹ (direction I h⁻¹ x) := (directions I).mul _ _ _
    have f (x : B) : subst I (g * h) x = subst I h (subst I g x) := (onRing I).mul _ _ _
    simp [Matrix.det_mul, mul_inv_rev, e, f, smul_smul]

/-- In volume coordinates the argument transformation is contragredient. -/
theorem onForms_apply (n : ℕ) (g : G) (a : Cochain I n) (v : Fin n → (σ →₀ ℂ)) :
    (onForms I n).op g a v =
      g.val.val.det • subst I g (a (direction I g⁻¹ ∘ v)) := rfl

/-- Equivariance of the differential follows from the covariance of each
coordinate multiplication and cancellation of the two direction changes. -/
theorem d_equivariant (n : ℕ) : Intertwines (onForms I n) (onForms I (n+1)) (d I n) := by
  intro g a
  ext v
  rw [onForms_apply]
  simp only [d, koszulCochainDifferential_apply, operators, LinearMap.comp_apply,
    LinearMap.mul_apply', map_sum, Finset.smul_sum, LinearMap.map_smul_of_tower,
    onForms_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : direction I g (direction I g⁻¹ (v i)) = v i :=
    ((directions I).mul g⁻¹ g (v i)).symm.trans (by rw [inv_mul_cancel, Action.one])
  simp only [Function.comp_apply, Units.smul_def, map_zsmul, map_mul, subst_coord, e]
  rw [smul_comm]
  rfl

/-- The action of the stabilizer on cycles. -/
def onCycles (n : ℕ) : Action G (cycles I n) :=
  (onForms I n).sub _ fun g x hx => by
    change d I n x = 0 at hx
    change d I n _ = 0
    rw [← d_equivariant, hx, map_zero]

/-- The action preserves boundaries, including the zero boundary at degree zero. -/
theorem preserves_bd (n : ℕ) (g : G) (x : Cochain I n) (hx : x ∈ boundaries I n) :
    (onForms I n).op g x ∈ boundaries I n := by
  cases n with
  | zero =>
    rw [boundaries, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨y, rfl⟩ := hx
    exact ⟨_, (d_equivariant I n g y).symm⟩

/-- Boundary representation in cohomological degree n. -/
def onBoundaries (n : ℕ) : Action G (boundaries I n) :=
  (onForms I n).sub _ (preserves_bd I n)

/-- The induced representation on Koszul homology. -/
def onHomology (n : ℕ) : Action G (Homology I n) :=
  (onCycles I n).quot (cycleRelations I n) fun g x hx => preserves_bd I n g x.val hx

/-- The boundary map with codomain its image. -/
def ontoBoundaries (n : ℕ) : Cochain I n →ₗ[ℂ] boundaries I (n+1) :=
  (d I n).rangeRestrict

/-- The inclusion of boundaries into cycles. -/
def intoCycles (n : ℕ) : boundaries I n →ₗ[ℂ] cycles I n :=
  Submodule.inclusion (bd_le I n)

end
end UnionCorr.ConeTor
