import StanleyConj.UnionMacTorGrading

/-!
# Exterior coordinates and their weights

On restriction to the diagonal subgroup each increasing tuple indexes
one copy of the coordinate algebra. The volume form contributes the product
over all directions. The inverse action on arguments cancels the factors
from the tuple itself, so the shift is the weight of its complement.
-/

set_option backward.isDefEq.respectTransparency false
open Module MvPolynomial Geo
namespace UnionCorr.ConeTor
open MonSymm
noncomputable section
variable {σ L : Type} [Fintype σ] [DecidableEq σ] {I : Ideal (MvPolynomial σ ℂ)}
  {S : Subgroup (linSymm I)} {wt : σ → L →₀ ℤ} (D : DiagonalLattice S wt)
local notation "B" => (MvPolynomial σ ℂ ⧸ I)

/-- Restriction of the n-th Koszul term to the diagonal subgroup. -/
abbrev term (S : Subgroup (linSymm I)) (n : ℕ) := (onForms I n).pull S.subtype

/-- The exterior weight shift in the volume form convention. -/
def shift (wt : σ → L →₀ ℤ) {n : ℕ} (u : Set.powersetCard σ n) : L →₀ ℤ :=
  ∑ i ∈ u.valᶜ, wt i

/-- On a basis direction the action of the subgroup is diagonal. -/
theorem direction_diag (s : S) (i : σ) : direction I s.val (Finsupp.single i 1) =
    (chars D).val (wt i) s • Finsupp.single i 1 := by
  rw [direction_single, val_coord, Finset.sum_eq_single i]
  · intro j _ hj
    simp [D.diagonal s.val s.property (Ne.symm hj)]
  · simp

/-- The determinant times the inverse weights of the arguments gives exactly
the product of the remaining coordinates. -/
theorem det_cancel [LinearOrder σ] (s : S) {n : ℕ} (u : Set.powersetCard σ n) :
    s.val.val.val.det *
      (∏ j, (chars D).val (wt (u.val.orderEmbOfFin u.property j)) s⁻¹) =
        (chars D).val (shift wt u) s := by
  have he : s.val.val.val.det = ∏ i, (chars D).val (wt i) s := by
    simp_rw [val_coord]
    exact (congrArg Matrix.det (D.diagonal _ s.property).diagonal_diag.symm).trans
      Matrix.det_diagonal
  have hp : (∏ j, (chars D).val (wt (u.val.orderEmbOfFin u.property j)) s⁻¹) =
      ∏ i ∈ u.val, (chars D).val (wt i) s⁻¹ := by
    refine Finset.prod_bij (fun j _ => u.val.orderEmbOfFin u.property j)
      (fun j _ => Finset.orderEmbOfFin_mem _ _ _) (fun _ _ _ _ h =>
        (u.val.orderEmbOfFin u.property).injective h) ?_ (fun _ _ => rfl)
    intro i hi
    obtain ⟨j, hj⟩ := (show i ∈ Set.range (u.val.orderEmbOfFin u.property) by
      rw [Finset.range_orderEmbOfFin]; exact hi)
    exact ⟨j, Finset.mem_univ j, hj⟩
  rw [he, hp, ← Finset.prod_compl_mul_prod u.val, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [← map_mul, mul_inv_cancel, map_one, Finset.prod_const_one, mul_one]
  simp [chars, shift, map_sum]

/-- Each exterior coordinate transforms by its complement weight times the
ordinary action on the coefficient algebra. -/
theorem coefficients_op [LinearOrder σ] {n : ℕ} (s : S) (a : Cochain I n)
    (u : Set.powersetCard σ n) :
    coefficients I n ((term S n).op s a) u =
      (chars D).val (shift wt u) s • (algebraAction S).op s (coefficients I n a u) := by
  rw [coefficients_apply, coefficients_apply]
  let i := u.val.orderEmbOfFin u.property
  let v := fun j => Finsupp.single (i j) (1 : ℂ)
  change (onForms I n).op s.val a v = _ • subst I s.val (a v)
  rw [onForms_apply]
  have hv : direction I s.val⁻¹ ∘ v = fun j => (chars D).val (wt (i j)) s⁻¹ • v j :=
    funext fun j => direction_diag D s⁻¹ (i j)
  rw [hv, a.map_smul_univ, map_smul, smul_smul, det_cancel D s u]

/-- A form has weight γ exactly when its coefficients have the indicated
shifted weights. -/
theorem term_weight [LinearOrder σ] {n : ℕ} (γ : L →₀ ℤ) (a : Cochain I n) :
    a ∈ (chars D).space (term S n) γ ↔ ∀ u, coefficients I n a u ∈
      (chars D).space (algebraAction S) (γ - shift wt u) := by
  have he (s : S) (u : Set.powersetCard σ n) :
      (chars D).val γ s = (chars D).val (shift wt u) s *
        (chars D).val (γ - shift wt u) s := by rw [← val_add, add_sub_cancel]
  constructor
  · intro h u s
    have e := coefficients_op D s a u
    rw [h s, map_smul, Pi.smul_apply, he s u, mul_smul] at e
    exact (smul_right_injective _ (val_ne_zero D _ _)) e.symm
  · intro h s
    apply (coefficients I n).injective
    funext u
    rw [coefficients_op D, h u s, map_smul, Pi.smul_apply, he s u, mul_smul]

/-- The weight space is a finite product of shifted coefficient spaces. -/
def termEquiv [LinearOrder σ] (n : ℕ) (γ : L →₀ ℤ) :
    (chars D).space (term S n) γ ≃ₗ[ℂ]
      ((u : Set.powersetCard σ n) → (chars D).space (algebraAction S) (γ - shift wt u)) where
  toFun a u := ⟨_, (term_weight D γ a.val).mp a.property u⟩
  invFun f := ⟨(coefficients I n).symm (fun u => (f u).val),
    (term_weight D γ _).mpr (by rw [LinearEquiv.apply_symm_apply]; exact fun u => (f u).property)⟩
  left_inv a := Subtype.ext ((coefficients I n).symm_apply_apply a.val)
  right_inv f := by
    funext u
    apply Subtype.ext
    exact congrFun ((coefficients I n).apply_symm_apply (fun u => (f u).val)) u
  map_add' a b := by ext u; simp
  map_smul' c a := by ext u; simp

/-- A positive grading gives finite weight spaces in every Koszul term. -/
theorem finite_term (hp : IsPositiveGrading wt) (n : ℕ) (γ : L →₀ ℤ) :
    Module.Finite ℂ ((chars D).space (term S n) γ) := by
  classical
  let : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  have (δ : L →₀ ℤ) := finite_algebra D hp δ
  exact Module.Finite.equiv (termEquiv D n γ).symm

/-- The contribution of the n-th term to the weightwise Euler characteristic. -/
theorem mult_term (n : ℕ) (γ : L →₀ ℤ) (hp : IsPositiveGrading wt) :
    (chars D).mult (term S n) γ =
      ∑ u : Set.powersetCard σ n, hilb wt I (γ - shift wt u) := by
  classical
  let : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  have (δ : L →₀ ℤ) := finite_algebra D hp δ
  unfold Characters.mult
  rw [(termEquiv D n γ).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun _ _ => mult_algebra D _

/-- A form splits into a finite sum of weights by decomposing each coefficient
and translating its finite set of weights by the complement weight. -/
theorem split_term (n : ℕ) : (chars D).Splits (term S n) := by
  classical
  let : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  intro a
  let e := coefficients I n
  choose t v hv he using fun u => split_algebra D (e a u)
  let r := fun u => (t u).image (fun δ => δ + shift wt u)
  let s := Finset.univ.biUnion r
  let b := fun γ u => if γ ∈ r u then v u (γ - shift wt u) else 0
  refine ⟨s, fun γ => e.symm (b γ), ?_, ?_⟩
  · intro γ _
    apply (term_weight D γ _).mpr
    change ∀ u, e (e.symm (b γ)) u ∈ _
    rw [e.apply_symm_apply]
    intro u
    unfold b
    split
    · rename_i h
      obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp h
      rw [add_sub_cancel_right]
      exact hv u δ hδ
    · exact Submodule.zero_mem _
  · apply e.injective
    rw [map_sum]
    funext u
    simp only [LinearEquiv.apply_symm_apply, Finset.sum_apply]
    have hr : r u ⊆ s := Finset.subset_biUnion_of_mem r (Finset.mem_univ u)
    rw [← Finset.sum_subset hr (fun γ _ hn => show b γ u = 0 by simp [b, hn])]
    unfold r
    rw [Finset.sum_image (add_left_injective _).injOn]
    refine Eq.trans (Finset.sum_congr rfl ?_) (he u)
    intro δ hδ
    simp [b, show δ + shift wt u ∈ r u from Finset.mem_image_of_mem _ hδ]

end
end UnionCorr.ConeTor
