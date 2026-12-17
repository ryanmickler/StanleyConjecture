import StanleyConj.GenGeometricWeyl
import StanleyConj.UnionKPolyAlg
import StanleyConj.GeoTwo

/-!
# Geometric Weyl invariance with repeated weights

For a diagonal subgroup of the linear stabilizer, use its normalizer modulo its
centralizer as in `GenGeometricWeyl`. A matrix in the normalizer can mix coordinates
of the same character. We compare graded pieces by the linear substitution itself.
A single nonzero determinant term suffices to compare the two lists of weights.
This permutation need not preserve the ideal.
-/

open MvPolynomial Geo

namespace UnionCorr.MonSymm

noncomputable section

variable {σ L : Type*} [Fintype σ] [DecidableEq σ]
  {I : Ideal (MvPolynomial σ ℂ)}

/-- A nonzero entry in row `i`, column `j` of a normalizer representative sends
the character of the j-th coordinate line to that of the i-th line. This does
not require the characters to separate the lines. -/
theorem weyl_smul_coordinateCharacter_of_ne_zero (S : Subgroup (linSymm I))
    (hd : ∀ t ∈ S, ((t : GL σ ℂ) : Matrix σ σ ℂ).IsDiag)
    (g : Subgroup.normalizer (S : Set (linSymm I))) {i j : σ}
    (hij : (((g : linSymm I) : GL σ ℂ) : Matrix σ σ ℂ) i j ≠ 0) :
    (QuotientGroup.mk g : geometricWeylGroup S) • coordinateCharacter S hd j =
      coordinateCharacter S hd i := by
  ext t
  let a : linSymm I := g
  let d : linSymm I := t
  let d' := a⁻¹ * d * a
  have hd' : d' ∈ S := (g⁻¹).2 d |>.mp t.property
  have hEq := congrArg (fun x : linSymm I => ((x : GL σ ℂ) : Matrix σ σ ℂ))
    (show a * d' = d * a by dsimp [d']; group)
  change ((a : GL σ ℂ) : Matrix σ σ ℂ) * ((d' : GL σ ℂ) : Matrix σ σ ℂ) =
    ((d : GL σ ℂ) : Matrix σ σ ℂ) * ((a : GL σ ℂ) : Matrix σ σ ℂ) at hEq
  have h := congrFun (congrFun hEq i) j
  rw [mul_isDiag_apply (hd d' hd'), isDiag_mul_apply (hd d t.property),
    mul_comm (((d : GL σ ℂ) : Matrix σ σ ℂ) i i)] at h
  rw [weyl_smul_character_apply, ← QuotientGroup.mk_inv, weylConj_mk]
  exact mul_left_cancel₀ hij h

/-- A weight-preserving linear substitution sends each variable to a homogeneous
linear form of its original weight in the target grading. -/
private theorem linSubst_graded (v u : σ → L →₀ ℤ) (g : GL σ ℂ)
    (h : ∀ i j, (g : Matrix σ σ ℂ) i j ≠ 0 → v i = u j) (i : σ) :
    IsWeightedHomogeneous u (linSubst g (X i)) (v i) := by
  rw [linSubst_X]
  refine IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
  by_cases hij : (g : Matrix σ σ ℂ) i j = 0
  · rw [hij, map_zero, zero_mul]
    exact isWeightedHomogeneous_zero _ _ _
  · rw [h i j hij]
    simpa using (isWeightedHomogeneous_C u ((g : Matrix σ σ ℂ) i j)).mul
      (isWeightedHomogeneous_X ℂ u j)

/-- An invertible matrix has a permutation of rows meeting a nonzero entry
in each column. -/
private theorem exists_nonzero_transversal (g : GL σ ℂ) :
    ∃ e : Equiv.Perm σ, ∀ j, (g : Matrix σ σ ℂ) (e j) j ≠ 0 := by
  have hdet := Matrix.GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_apply] at hdet
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hn : ∏ j, (g : Matrix σ σ ℂ) (e j) j ≠ 0 :=
    fun hz => he (by rw [hz, smul_zero])
  exact ⟨e, fun j => Finset.prod_ne_zero_iff.mp hn j (Finset.mem_univ j)⟩

/-- An invertible matrix matching two gradings on every nonzero entry matches
their multisets of weights, by any nonvanishing term of its determinant. -/
private theorem weights_eq_of_linear (v u : σ → L →₀ ℤ) (g : GL σ ℂ)
    (h : ∀ i j, (g : Matrix σ σ ℂ) i j ≠ 0 → v i = u j) :
    (Finset.univ : Finset σ).val.map v = (Finset.univ : Finset σ).val.map u := by
  obtain ⟨e, he⟩ := exists_nonzero_transversal g
  have hu : v ∘ e = u := funext fun j => h _ _ (he j)
  rw [← hu, ← Multiset.map_map]
  have hm : (Finset.univ : Finset σ).val.map e = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv e)
  rw [hm]

/-- Two gradings related by a linear symmetry of the ideal give the same
K-polynomial, even when the symmetry mixes coordinates in a weight space. -/
theorem kPoly_eq_of_linear (v u : σ → L →₀ ℤ) (g : linSymm I)
    (h : ∀ i j, ((g : GL σ ℂ) : Matrix σ σ ℂ) i j ≠ 0 → v i = u j) :
    kPoly v I = kPoly u I := by
  let a : GL σ ℂ := g
  let φ := AlgEquiv.ofAlgHom (linSubst a) (linSubst a⁻¹)
    (by rw [linSubst_comp, inv_mul_cancel, linSubst_one])
    (by rw [linSubst_comp, mul_inv_cancel, linSubst_one])
  have hf : ∀ γ f, IsWeightedHomogeneous v f γ → IsWeightedHomogeneous u (φ f) γ :=
    fun _ _ hp => StairTC.isWeightedHomogeneous_algHom _ (linSubst_graded v u a h) hp
  have hr : ∀ γ f, IsWeightedHomogeneous u f γ → IsWeightedHomogeneous v (φ.symm f) γ := by
    intro γ f hp
    have he : φ (weightedHomogeneousComponent v γ (φ.symm f)) = φ (φ.symm f) := by
      rw [← show weightedHomogeneousComponent u γ (φ (φ.symm f)) =
        φ (weightedHomogeneousComponent v γ (φ.symm f)) from
          KTheory.component_map v u φ.toAlgHom.toLinearMap hf _ _, φ.apply_symm_apply]
      exact hp.weightedHomogeneousComponent_same
    rw [← φ.injective he]
    exact weightedHomogeneousComponent_mem _ _ _
  have hi : I.map φ = I := map_linSubst_eq a I g.property
  have hh : hilb u I = hilb v I := by
    funext γ
    simpa only [hi] using KWReverse.hilb_map_equiv v u φ hf hr I γ
  rw [kPoly_eq_altSum, kPoly_eq_altSum, StairTC.altSum_eq_altSumM,
    StairTC.altSum_eq_altSumM, weights_eq_of_linear v u a h, hh]

/-- A character lattice for the chosen diagonal subgroup. The embedding records
how abstract lattice elements are evaluated on the subgroup. -/
structure DiagonalLattice (S : Subgroup (linSymm I)) (wt : σ → L →₀ ℤ) where
  diagonal : ∀ t ∈ S, ((t : GL σ ℂ) : Matrix σ σ ℂ).IsDiag
  character : (L →₀ ℤ) →+ Additive (S →* ℂ)
  faithful : Function.Injective character
  coordinate : ∀ i, (character (wt i)).toMul = coordinateCharacter S diagonal i

/-- A character lattice with the action by inverse conjugation, in the
convention of `weyl_smul_character_apply`. -/
structure WeylGrading (S : Subgroup (linSymm I)) (wt : σ → L →₀ ℤ)
    extends DiagonalLattice S wt where
  action : geometricWeylGroup S →* Multiplicative (AddAut (L →₀ ℤ))
  conjugation : ∀ w γ, (character ((action w).toAdd γ)).toMul =
    w • (character γ).toMul

namespace DiagonalLattice

variable {S : Subgroup (linSymm I)} {wt : σ → L →₀ ℤ} (D : DiagonalLattice S wt)

/-- The group generated by the coordinate characters is stable under the
geometric Weyl action, even if some coordinates have equal characters. -/
theorem exists_conjugate (gen : AddSubgroup.closure (Set.range wt) = ⊤)
    (w : geometricWeylGroup S) (γ : L →₀ ℤ) :
    ∃ δ, (D.character δ).toMul = w • (D.character γ).toMul := by
  let f : (L →₀ ℤ) →+ Additive (S →* ℂ) :=
    { toFun := fun x => Additive.ofMul (w • (D.character x).toMul)
      map_zero' := by rw [map_zero]; rfl
      map_add' := by intro x y; rw [map_add]; rfl }
  change ∃ δ, D.character δ = f γ
  have hg : γ ∈ AddSubgroup.closure (Set.range wt) := by rw [gen]; trivial
  induction hg using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    obtain ⟨e, he⟩ := exists_nonzero_transversal (g.val : GL σ ℂ)
    refine ⟨wt (e i), ?_⟩
    apply Additive.toMul.injective
    change _ = (QuotientGroup.mk g : geometricWeylGroup S) • (D.character (wt i)).toMul
    rw [D.coordinate, D.coordinate]
    exact (weyl_smul_coordinateCharacter_of_ne_zero S D.diagonal g (he i)).symm
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  | neg x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨-a, ?_⟩
    calc
      D.character (-a) = D.character (-a) + (f x + f (-x)) := by
        rw [← map_add, add_neg_cancel, map_zero, add_zero]
      _ = f (-x) := by rw [← add_assoc, ← ha, ← map_add, neg_add_cancel, map_zero, zero_add]

/-- On a lattice generated by the ambient weights, inverse conjugation determines
a lattice action of the geometric Weyl group. No monomial representatives or
separate lattice action have to be supplied. -/
def weylGrading (gen : AddSubgroup.closure (Set.range wt) = ⊤) : WeylGrading S wt := by
  let r (w : geometricWeylGroup S) (x : L →₀ ℤ) := (D.exists_conjugate gen w x).choose
  have hr (w : geometricWeylGroup S) (x : L →₀ ℤ) :
      (D.character (r w x)).toMul = w • (D.character x).toMul :=
    (D.exists_conjugate gen w x).choose_spec
  have h1 (x : L →₀ ℤ) : r 1 x = x := by
    apply D.faithful
    apply Additive.toMul.injective
    rw [hr, one_smul]
  have hm (w v : geometricWeylGroup S) (x : L →₀ ℤ) : r (w * v) x = r w (r v x) := by
    apply D.faithful
    apply Additive.toMul.injective
    rw [hr, hr, hr, mul_smul]
  let e (w : geometricWeylGroup S) : AddAut (L →₀ ℤ) :=
    { toFun := r w
      invFun := r w⁻¹
      left_inv := fun x => by rw [← hm, inv_mul_cancel, h1]
      right_inv := fun x => by rw [← hm, mul_inv_cancel, h1]
      map_add' := by
        intro x y
        apply D.faithful
        apply Additive.toMul.injective
        rw [hr, map_add D.character, map_add D.character]
        change _ = (D.character (r w x)).toMul * (D.character (r w y)).toMul
        rw [hr, hr]
        rfl }
  let ρ : geometricWeylGroup S →* Multiplicative (AddAut (L →₀ ℤ)) :=
    MonoidHom.mk' (fun w => Multiplicative.ofAdd (e w)) (by
      intro w v
      apply Multiplicative.toAdd.injective
      exact AddEquiv.ext (hm w v))
  exact { toDiagonalLattice := D, action := ρ, conjugation := hr }

end DiagonalLattice

/-- The geometric Weyl group fixes the K-polynomial coefficient by coefficient.
This holds for every diagonal subgroup with the indicated character lattice,
including those with repeated coordinate weights. -/
theorem WeylGrading.kPoly_invariant {S : Subgroup (linSymm I)} {wt : σ → L →₀ ℤ}
    (D : WeylGrading S wt) (w : geometricWeylGroup S) (γ : L →₀ ℤ) :
    kPoly wt I ((D.action w).toAdd γ) = kPoly wt I γ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
  let r := (D.action (QuotientGroup.mk g)).toAdd
  have h : ∀ i j, (((g : linSymm I) : GL σ ℂ) : Matrix σ σ ℂ) i j ≠ 0 →
      wt i = r (wt j) := by
    intro i j hij
    apply D.faithful
    apply Additive.toMul.injective
    dsimp only [r]
    rw [D.coordinate, D.conjugation, D.coordinate]
    exact (weyl_smul_coordinateCharacter_of_ne_zero S D.diagonal g hij).symm
  conv_lhs => rw [kPoly_eq_of_linear wt (fun j => r.toAddMonoidHom (wt j)) g.val h]
  exact KWReverse.kPoly_comp_inj r.toAddMonoidHom r.injective wt I γ

end

end UnionCorr.MonSymm
