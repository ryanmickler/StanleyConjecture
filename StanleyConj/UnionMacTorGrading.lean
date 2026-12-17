import StanleyConj.UnionMacTorAction
import StanleyConj.GenGeometricWeylK
import StanleyConj.GeoKrullHilb

/-!
# The weight spaces of the coordinate algebra

A diagonal lattice separates the weights in the polynomial grading.
The image of a graded piece in the quotient is exactly the corresponding
weight space, including when several variables have the same weight.
-/

open Module MvPolynomial Geo
namespace UnionCorr.ConeTor
open MonSymm
noncomputable section
variable {σ L : Type} [Fintype σ] [DecidableEq σ] {I : Ideal (MvPolynomial σ ℂ)}
  {S : Subgroup (linSymm I)} {wt : σ → L →₀ ℤ} (D : DiagonalLattice S wt)
local notation "B" => (MvPolynomial σ ℂ ⧸ I)

/-- Evaluate a lattice element as a character of the diagonal subgroup. -/
def chars : Characters S (L →₀ ℤ) where
  val γ := (D.character γ).toMul
  inj := fun _ _ h => D.faithful (Additive.toMul.injective h)

/-- Lattice addition multiplies the character values. -/
theorem val_add (γ δ : L →₀ ℤ) (s : S) :
    (chars D).val (γ + δ) s = (chars D).val γ s * (chars D).val δ s := by
  simp [chars]

/-- A character of a group never vanishes. -/
theorem val_ne_zero (γ : L →₀ ℤ) (s : S) : (chars D).val γ s ≠ 0 :=
  ((Group.isUnit s).map ((chars D).val γ)).ne_zero

/-- The coordinate characters are the diagonal entries. -/
theorem val_coord (i : σ) (s : S) : (chars D).val (wt i) s = s.val.val.val i i :=
  DFunLike.congr_fun (D.coordinate i) s

/-- Diagonal substitution acts by the graded character on homogeneous polynomials. -/
theorem subst_homogeneous (s : S) {p : MvPolynomial σ ℂ} {γ : L →₀ ℤ}
    (hp : p.IsWeightedHomogeneous wt γ) :
    linSubst s.val.val p = C ((chars D).val γ s) * p := by
  have hx (i : σ) : linSubst s.val.val (X i) = C ((chars D).val (wt i) s) * X i := by
    rw [linSubst_X, val_coord, Finset.sum_eq_single i]
    · intro j _ hj
      simp [D.diagonal s.val s.property (Ne.symm hj)]
    · simp
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ ihp ihq => rw [map_add, ihp, ihq, mul_add]
  | monomial d r hd =>
    have hprod : ∏ i ∈ d.support, ((chars D).val (wt i) s) ^ d i = (chars D).val γ s := by
      rw [← hd]
      change _ = (D.character (d.sum fun i k => k • wt i)).toMul s
      simp [Finsupp.sum, chars, map_sum, map_nsmul]
    rw [monomial_eq]
    simp only [Finsupp.prod, map_mul, algHom_C, algebraMap_eq, map_prod, map_pow, hx,
      mul_pow, Finset.prod_mul_distrib]
    simp_rw [← map_pow C]
    rw [← map_prod C, hprod]
    ring

/-- Restriction of the coordinate algebra action to S. -/
abbrev algebraAction (S : Subgroup (linSymm I)) := (onRing I).pull S.subtype

/-- A homogeneous polynomial gives a weight vector in the quotient. -/
theorem mk_weight {γ : L →₀ ℤ} {p : MvPolynomial σ ℂ} (hp : p ∈ gradedPiece wt γ) :
    Ideal.Quotient.mk I p ∈ (chars D).space (algebraAction S) γ := by
  intro s
  change Ideal.Quotient.mk I (linSubst s.val.val p) = _
  rw [subst_homogeneous D s hp, map_mul]
  exact (congrArg (· * Ideal.Quotient.mk I p) ((Ideal.Quotient.mkₐ ℂ I).commutes _)).trans
    (Algebra.smul_def _ _).symm

/-- The coordinate algebra is a sum of weight spaces, with finite support
for each polynomial class. -/
theorem split_algebra : (chars D).Splits (algebraAction S) := by
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  let h := weightedHomogeneousComponent_finsupp (w := wt) p
  refine ⟨h.toFinset, fun γ => Ideal.Quotient.mk I (weightedHomogeneousComponent wt γ p),
    fun γ _ => mk_weight D (weightedHomogeneousComponent_mem _ _ _), ?_⟩
  rw [← map_sum, ← finsum_eq_sum _ h, finsum_weightedHomogeneousComponent]

/-- Projection from the graded piece to its weight space. -/
def pieceMap (γ : L →₀ ℤ) :
    gradedPiece wt γ →ₗ[ℂ] (chars D).space (algebraAction S) γ :=
  ((Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp (gradedPiece wt γ).subtype).codRestrict _
    fun p => mk_weight D p.property

/-- A weight vector admits a representative of the same weight. Indeed all
other components of any representative vanish in the quotient. -/
theorem pieceMap_surj (γ : L →₀ ℤ) : Function.Surjective (pieceMap D γ) := by
  classical
  rintro ⟨x, hx⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  let h := weightedHomogeneousComponent_finsupp (w := wt) p
  let v := fun δ => Ideal.Quotient.mk I (weightedHomogeneousComponent wt δ p)
  have he : ∑ δ ∈ h.toFinset, v δ = Ideal.Quotient.mk I p := by
    unfold v
    rw [← map_sum, ← finsum_eq_sum _ h, finsum_weightedHomogeneousComponent]
  refine ⟨⟨_, weightedHomogeneousComponent_mem wt p γ⟩, Subtype.ext ?_⟩
  change v γ = Ideal.Quotient.mk I p
  rw [← he] at hx ⊢
  symm
  apply Finset.sum_eq_single
  · exact (chars D).single_weight _ v (fun δ _ => mk_weight D
      (weightedHomogeneousComponent_mem _ _ _)) hx
  · intro hn
    have hz : weightedHomogeneousComponent wt γ p = 0 :=
      Classical.byContradiction fun hne => hn (h.mem_toFinset.mpr hne)
    unfold v
    rw [hz, map_zero]

/-- The Hilbert multiplicity is the dimension of the simultaneous weight space. -/
theorem mult_algebra (γ : L →₀ ℤ) :
    (chars D).mult (algebraAction S) γ = hilb wt I γ := by
  have hk : LinearMap.ker (pieceMap D γ) =
      (I.restrictScalars ℂ).comap (gradedPiece wt γ).subtype := by
    ext p
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  unfold hilb
  rw [← hk]
  exact (LinearMap.quotKerEquivOfSurjective (pieceMap D γ) (pieceMap_surj D γ)).finrank_eq.symm

/-- Positivity of the grading makes each coordinate algebra weight finite. -/
theorem finite_algebra (hp : IsPositiveGrading wt) (γ : L →₀ ℤ) :
    Module.Finite ℂ ((chars D).space (algebraAction S) γ) := by
  obtain ⟨χ, hχ⟩ := hp
  have := KrullAux.finite_gradedPiece χ wt hχ γ
  exact Module.Finite.of_surjective (pieceMap D γ) (pieceMap_surj D γ)

end
end UnionCorr.ConeTor
